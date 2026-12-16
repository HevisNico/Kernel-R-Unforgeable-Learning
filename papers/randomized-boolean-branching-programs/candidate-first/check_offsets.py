"""Finite checks for 'Only the offsets need a public choice'.

This small instance tests the rank and counting identities, not the
asymptotic error bound. No dependencies outside the standard library.
"""
from functools import cache
from fractions import Fraction
from itertools import combinations, product


def dot(x, y):
    return (x & y).bit_count() & 1


def mat(rows, x):
    return sum(dot(r, x) << j for j, r in enumerate(rows))


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def complete(old, proposed):
    """Retain independent rows, then fill missing places by basis extension."""
    picked = list(old)
    for x in (*proposed, *(1 << i for i in range(8))):
        if len(picked) == len(old) + len(proposed):
            break
        if rank(picked + [x]) > len(picked):
            picked.append(x)
    assert len(picked) == len(old) + len(proposed)
    return tuple(picked[len(old):])


H = (0xaa, 0xcc, 0xf0)  # all eight three-bit columns
Z = [mat(H, x) for x in range(256)]
A = [complete(H, ((17 * z + 15) & 255,)) for z in range(8)]
B = {(z, a): complete(H + A[z], ((29 * z + 83 * a + 1) & 255,
                                  (117 * z + 53 * a + 128) & 255))
     for z in range(8) for a in range(2)}
F = [mat(A[Z[x]], x) for x in range(256)]
G = [mat(B[Z[x], F[x]], x) for x in range(256)]


def mult(a, b):
    # GF(4) with t^2=t+1
    x = a if b & 1 else 0
    if b & 2:
        x ^= (a << 1) ^ (7 if a & 2 else 0)
    return x


words = [tuple(mult(u, s) ^ v for s in range(4))
         for u, v in product(range(4), repeat=2)]
for a, b in combinations(range(4), 2):
    assert len({(w[a], w[b]) for w in words}) == 16


def check_balance():
    directions = {}
    for i, j in product(range(16), repeat=2):
        shift = words[i] + words[j]
        fibres = [[] for _ in range(64)]
        for x in range(256):
            y = (F[x] << 2) + (G[x] ^ shift[Z[x]])
            fibres[8 * Z[x] + y].append(x)
        for key, cell in enumerate(fibres):
            assert len(cell) == 4
            z, y = divmod(key, 8)
            dirs = tuple(sorted(x ^ cell[0] for x in cell))
            assert all(mat(H + A[z] + B[z, y >> 2], x) == 0 for x in dirs)
            assert directions.setdefault((z, y >> 2), dirs) == dirs
    print("balanced tables / affine cells checked:", 256, 256 * 64)


def survives(rows, free):
    return rank([x & free for x in rows])


def count_by_convolution(histograms, target):
    coeff = [1]
    for hist in histograms:
        nxt = [0] * (len(coeff) + len(hist) - 1)
        for i, c in enumerate(coeff):
            for j, h in enumerate(hist):
                nxt[i+j] += c*h
        coeff = nxt
    return sum(coeff[max(0, target):])


@cache
def group_counts(lists):
    counts = tuple(sum((lists[s] >> w[s]) & 1 for s in range(4)) for w in words)
    sizes = [v.bit_count() for v in lists]
    total = sum(sizes)
    assert sum(counts) == 4 * total
    # Multiply the exact variance identity by 16^2.
    assert 16 * sum(v*v for v in counts) - sum(counts)**2 == (
        16 * sum(b*(4-b) for b in sizes))
    return counts


def check_lists():
    ntests = entries = excluded = checked = 0
    for free in range(256):
        if free.bit_count() != 5:
            continue
        assert survives(H, free) == 3
        ok = {(z, a): survives(H + A[z] + B[z, a], free) == 5
              for z in range(8) for a in range(2)}
        for j in range(8):
            bit = 1 << j
            if not (free & bit):
                continue
            leaf = free ^ bit
            h = survives(H, leaf)
            assert h >= 2
            onto = [survives(H + A[z], leaf) == h + 1 for z in range(8)]
            for ans in range(256):
                if ans & free:
                    continue
                points = [x for x in range(256) if x & ~free == ans]
                for label in range(4):
                    accept = [x for x in points if label >> int(bool(x & bit)) & 1]
                    for a, b in product(range(2), range(4)):
                        sets = [0]*8
                        passing = hits = 0
                        for x in accept:
                            z = Z[x]
                            if not onto[z] or not ok[z, a]:
                                excluded += 1
                                continue
                            passing += 1
                            if F[x] == a:
                                offset = b ^ G[x]
                                assert sets[z] & (1 << offset) == 0
                                sets[z] |= 1 << offset
                                hits += 1
                        assert 2*hits == passing
                        assert hits == sum(v.bit_count() for v in sets)
                        ntests += 1
                        entries += hits
                        c0 = group_counts(tuple(sets[:4]))
                        c1 = group_counts(tuple(sets[4:]))
                        if ntests % 151 == 0:
                            # Compare the selected counts with the actual hits.
                            for c, e in product(range(16), repeat=2):
                                shift = words[c] + words[e]
                                actual = sum(F[x] == a and (G[x] ^ shift[Z[x]]) == b
                                             for x in accept)
                                assert actual >= c0[c] + c1[e]
                                checked += 1
                            # One block per group in this finite product example.
                            bad = [tuple(int(4*v < sum(s.bit_count() for s in chunk))
                                         for v in counts)
                                   for counts, chunk in [(c0, sets[:4]), (c1, sets[4:])]]
                            hist = [(g.count(0), g.count(1)) for g in bad]
                            for threshold in range(4):
                                assert count_by_convolution(hist, threshold) == sum(
                                    x+y >= threshold for x in bad[0] for y in bad[1])
                                for x in bad[0]:
                                    assert count_by_convolution(hist[1:], threshold-x) == sum(
                                        x+y >= threshold for y in bad[1])
    assert ntests == 71680 and entries and excluded
    print("labelled tests / distinct entries / skipped incidences:", ntests, entries, excluded)
    print("distinct group lists / real-count comparisons:", group_counts.cache_info().currsize, checked)


def check_observer():
    """Exact optimal TV by dynamic programming for every finite table."""
    levels = [{0: (1 << 256)-1}]
    transitions = []
    masks = [sum(1 << x for x in range(256) if x >> j & 1) for j in range(8)]
    for depth in range(4):
        cells = {}
        pairs = []
        for mask in levels[-1].values():
            choices = []
            for selector in masks:
                right = mask & selector
                left = mask ^ right
                if left and right:
                    choices.append((cells.setdefault(left, len(cells)),
                                    cells.setdefault(right, len(cells))))
            pairs.append(choices)
        transitions.append(pairs)
        levels.append(dict(enumerate(cells)))
    assert len(levels[4]) == 1120

    @cache
    def best(fibre):
        # Each ideal four-read transcript has probability 1/16.
        values = [max(0, (fibre & mask).bit_count() - 2) for mask in levels[4].values()]
        for layer in transitions[::-1]:
            values = [max(values[i] + values[j] for i, j in choices) for choices in layer]
        return values[0]

    gaps = {}
    for i, j in product(range(16), repeat=2):
        shift = words[i] + words[j]
        fibres = [0] * 8
        for x in range(256):
            y = (F[x] << 2) + (G[x] ^ shift[Z[x]])
            fibres[y] |= 1 << x
        gaps[i, j] = Fraction(sum(best(f) for f in fibres), 256)
    print("exact advantage, zero / best / worst:", gaps[0, 0], min(gaps.values()), max(gaps.values()))
    assert min(gaps.values()) < gaps[0, 0] <= max(gaps.values())


if __name__ == "__main__":
    check_balance()
    check_lists()
    check_observer()
