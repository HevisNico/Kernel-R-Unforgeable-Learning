"""Reproducible checks for the parity argument. Run with Python 3.10+ and assertions."""

from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

from grid import check_grid
from pairs import check_pairs
from rate import check_rate
from weights import Circuit, check_cost


def powers(ell, modulus):
    """Check that the powers of X cover all nonzero elements, in a tiny binary field."""
    a = 1
    seq = []
    for _ in range((1 << ell) - 1):
        seq.append(a)
        a <<= 1
        if a >> ell:
            a ^= modulus
    assert a == 1 and set(seq) == set(range(1, 1 << ell))
    return seq


def parity(x):
    return x.bit_count() & 1


def check_all_sets():
    # A primitive element 1+t of F3[t]/(t^2+1).
    f9 = [(1, 0)]
    for _ in range(8):
        x, y = f9[-1]
        f9.append(((x - y) % 3, (x + y) % 3))
    assert f9.pop() == f9[0] and len(set(f9)) == 8
    for p in (2, 3):
        if p == 2:
            table = [[parity(a & v) for v in powers(3, 0b1011)] for a in range(8)]
        else:
            table = [[(a * x + b * y) % p for x, y in f9] for a, b in product(range(3), repeat=2)]
        order = len(table) - 1
        hits = Counter()
        for exps in product(range(order), repeat=3):
            values = [sum(e for i, e in enumerate(exps) if z >> i & 1) % order for z in range(8)]
            for linear in table:
                hits[tuple(linear[i] for i in values)] += 1
        m = sum(hits.values())
        counts = [0] * 256
        for row, times in hits.items():
            subtotal = [0]
            for a in row:
                subtotal += [(v + a) % p for v in subtotal]
            for i, v in enumerate(subtotal):
                if v:
                    counts[i] += times
        assert counts[0] == 0 and 4 * min(counts[1:]) >= m
        print(f"F{order + 1}: all 255 nonempty sets, minimum nonzero count {min(counts[1:])}/{m}")


def s3_table():
    group = list(permutations(range(3)))
    index = {x: i for i, x in enumerate(group)}
    return [[index[tuple(p[i] for i in q)] for q in group] for p in group]


def check_mask():
    """Tiny mask test. Use (xy,yx), a free letter and the core (zt,tz)."""
    times = s3_table()
    inv = [row.index(0) for row in times]
    group = range(6)
    pairs = Counter((times[x][y], times[y][x]) for x, y in product(group, repeat=2))
    actual = Counter()
    for x, y, g, z, t in product(group, repeat=5):
        p = times[x][y]
        actual[p, times[y][x], times[p][g], times[p][times[z][t]], times[p][times[t][z]]] += 1
    for p, q, m, r, s in product(group, repeat=5):
        core = pairs[times[inv[p]][r], times[inv[p]][s]]
        assert actual[p, q, m, r, s] == pairs[p, q] * core
    for r, s in product(group, repeat=2):
        assert bool(actual[0, 0, 0, r, s]) == bool(pairs[r, s])
    print(f"S3 public mask: all 7776 output multiplicities, {len(actual)} nonempty, 36 core restrictions")


def small_map():
    """S3 host on four letters. The first two outputs determine all except x."""
    times = s3_table()
    for x, y, z, t in product(range(6), repeat=4):
        a, b = times[x][y], times[z][t]
        code = x + (y << 3) + (z << 6) + (t << 9)
        yield code, (a, b, times[a][b], times[b][a], x)


def rows_on_host(words):
    rng = Random(260218)
    p = powers(5, 0b100101)
    columns = [sum(((z >> bit) & 1) << i for i, z in enumerate(words)) for bit in range(12)]
    rows = []
    for _ in range(36):
        exps = [rng.randrange(31) for _ in range(12)]
        linear = rng.randrange(32)
        table = [parity(linear & v) for v in p]
        circuit = Circuit(12)
        circuit.build(exps, table)
        mask = circuit.evaluate(columns, (1 << len(words)) - 1)
        rows.append(mask)
    return rows


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


def check_host():
    words = dict(small_map())
    rows = rows_on_host(words)
    image = set(words.values())
    assert len(words) == 1296 and len(image) == 216
    # Bit j of each mask corresponds to the j-th history.
    by_word = defaultdict(int)
    for i, value in enumerate(words.values()):
        by_word[value] |= 1 << i
    assert all(group.bit_count() == 6 for group in by_word.values())

    for sample, threshold in [((0, 1), 2), ((0, 1, 4), 1)]:
        def key(word):
            return tuple(word[j] for j in sample)

        fibers = defaultdict(int)
        for word, mask in by_word.items():
            fibers[key(word)] |= mask
        selected = {}
        sizes = []
        for x, mask in fibers.items():
            j = next(i for i, row in enumerate(rows) if parity(row & mask))
            selected[x] = mask & rows[j]
            sizes.append(selected[x].bit_count())
        assert all(size % 2 == 1 for size in sizes)
        if threshold == 2:
            assert min(sizes) >= 3  # No sample class in this trial uses a singleton.

        accepted = Counter()
        for y in product(range(6), repeat=5):
            distances = {word: distance(y, word) for word in image}
            near = sum(by_word[word] for word, d in distances.items() if d < threshold)
            answer = parity(selected.get(key(y), 0) & near)
            nearest = min(distances.values())
            if nearest == 0:
                assert answer == 1
            if nearest >= threshold:
                assert answer == 0
            accepted[nearest] += answer
        kind = "gap" if threshold == 2 else "exact"
        print(f"S3 {kind}: {len(fibers)} sampled fibers, first odd sizes {min(sizes)}"
              f"..{max(sizes)}, all 7776 queries, {accepted[0]} yes,"
              f" {accepted[1]} accepted at distance one")


def check_blocks():
    """Check all mismatch sets, including omitted positions and a short final block."""
    trials = 0
    for v, width, threshold, gap in [(9, 2, 2, 5), (11, 3, 2, 7), (15, 3, 3, 10)]:
        retained = v - gap + width * threshold
        assert 0 < retained < v

        def block_masks(length):
            return [((1 << min(width, length - i)) - 1) << i
                    for i in range(0, length, width)]

        blocks = block_masks(retained)
        for mask in range(1 << v):
            marks = sum(bool(mask & block) for block in blocks)
            if mask.bit_count() < threshold:
                assert marks < threshold
            if mask.bit_count() >= gap:
                assert marks >= threshold
            trials += 1
        # Omitting one more full block can fail. Fill the omitted positions
        # and the first threshold - 1 blocks of the shorter comparison.
        fewer = retained - width
        bad = ((1 << v) - (1 << fewer)) | ((1 << (width * (threshold - 1))) - 1)
        assert bad.bit_count() == gap
        assert sum(bool(bad & block) for block in block_masks(fewer)) == threshold - 1
    print(f"Block check: {trials} mismatch sets, with omissions and partial final blocks")


def check_composition():
    trials = 0
    for p in (2, 3, 5, 7):
        for count, guess in product(range(37), range(p)):
            extensions = 1 + (p - 1) * (count + (-guess) % p)**(p - 1)
            assert extensions % p == (guess == count % p)
            trials += 1
        # The second count depends on the guess at the first gate.
        for first, target in product(range(17), range(p)):
            total = 0
            for a, b in product(range(p), repeat=2):
                second = a * a + 3
                if (a + b) % p == target:
                    total += (1 - (first - a)**(p - 1)) * (1 - (second - b)**(p - 1))
            assert total % p == ((first + first * first + 3) % p == target)
    print(f"Local counts: {trials} checks, plus dependent calls modulo 2,3,5,7")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_pairs()
    check_grid()
    check_mask()
    check_rate(s3_table())
    check_all_sets()
    check_cost()
    check_host()
    check_blocks()
    check_composition()
