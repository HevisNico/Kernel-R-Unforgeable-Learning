"""Finite checks for 'What can message comparisons miss?'

Run python3 -B probes.py with assertions enabled. Uses Python 3.10+.
"""
from collections import defaultdict
from itertools import combinations, product
from math import comb


def linear(cols, v):
    result = 0
    for j, col in enumerate(cols):
        if (v >> j) & 1:
            result ^= col
    return result


def translate_masks(B, t):
    """For each linear A, partition the probe positions by their hidden value."""
    size = 1 << t
    for cols in product(range(size), repeat=B):
        offsets = [linear(cols, v) for v in range(1 << B)]
        yield tuple(sum(1 << (size*v+(h ^ shift))
                        for v, shift in enumerate(offsets)) for h in range(size))


def moments():
    masks = list(translate_masks(2, 2))
    constants = {1: 1.0}
    for l in (2, 3, 4):
        constants[l] = 2*sum(constants[i]**(i/l) * constants[l-i]**((l-i)/l)
                             for i in range(1, l))
    roots = {l: [j**(1/l) for j in range(5)] for l in (2, 3, 4)}
    first = {l: 17 for l in (2, 3, 4)}
    for probe in range(1 << 16):
        total = probe.bit_count()
        hits = {l: [] for l in (2, 3, 4)}
        for columns in masks:
            loads = [(column & probe).bit_count() for column in columns]
            for l in hits:
                hits[l].append(sum(x >= l for x in loads))
        for l, sizes in hits.items():
            moment = sum(roots[l][s] for s in sizes)/len(masks)
            assert moment <= constants[l]*total/4**((l-1)/l) + 1e-10
            if min(sizes):
                first[l] = min(first[l], total)
                if l == 2:
                    assert comb(total, 2) >= 4
                if l == 3:
                    assert comb(total, 3) >= 16
    assert list(first.values()) == [4, 7, 12]
    print("Moments: 65536 probe sets times 16 maps,"
          " minimum probes forcing 2, 3, 4 hits", list(first.values()))


def coverage():
    cases = 0
    for B, t in ((2, 3), (2, 6), (3, 3)):
        for l in range(2, min(5, 1 << B)+1):
            # Round-robin parts include empty parts when t < l.
            parts = [sum(1 << j for j in range(i, t, l)) for i in range(l)]
            size = 1 << t
            seen = set()
            for cols in product(range(size), repeat=B):
                offsets = [linear(cols, v) for v in range(l)]
                h = sum(mask & x for mask, x in zip(parts, offsets))
                cells = [(v, h ^ x) for v, x in enumerate(offsets)]
                assert all(x & parts[v] == 0 for v, x in cells)
                assert [z for z in range(size)
                        if all((z ^ x) & p == 0 for x, p in zip(offsets, parts))] == [h]
                seen.update(cells)
                cases += 1
            q = sum(1 << (t-mask.bit_count()) for mask in parts)
            assert len(seen) == q
            if l == 3:
                assert q**3 == 27*size**2
    # The first three rows have shifts zero, a and b. Pin the revealed
    # coordinates of a and b, then split the rest.
    advice = 0
    for r in range(5):
        pinned = (1 << r)-1
        parts = [sum(1 << j for j in range(r+i, 4, 3)) for i in range(3)]
        for a, b in product(range(16), repeat=2):
            offsets = (0, a, b)
            hits = [h for h in range(16)
                    if all((h ^ u) & (pinned | p) == (u & pinned)
                           for p, u in zip(parts, offsets))]
            assert len(hits) == 1
            advice += 1
    print(f"Split: {cases} cases, every selected cell needed in its split,"
          f" {advice} advice checks")


def interpolation():
    masks = list(translate_masks(2, 2))
    minima = []
    for k in (2, 3):
        # On the common/private examples, a shared coloring is possible
        # exactly when some translation aligns fewer than k private cells
        # in every column (there are four rows).
        values = [int(any(all((s & h).bit_count() < k for h in partition)
                          for partition in masks)) for s in range(1 << 16)]
        assert values[0] == 1 and values[-1] == 0
        first = min((s.bit_count(), s) for s, bit in enumerate(values) if not bit)
        assert all(not ok or s & first[1] != first[1] for s, ok in enumerate(values))
        coeff = values.copy()
        for i in range(16):
            bit = 1 << i
            for s in range(1 << 16):
                if s & bit:
                    coeff[s] = (coeff[s]-coeff[s ^ bit]) % 3
        assert min(s.bit_count() for s in range(1, len(coeff)) if coeff[s]) == first[0]
        if k == 2:
            assert comb(first[0], 2) >= 4
        minima.append(first[0])
    assert minima == [4, 7]
    print("Interpolation: first nonconstant degrees for the private arrays", minima)


# Width four gives four version/orientation pairs of slots and enough spare
# cells for the rule. The low two bits at addresses 1,3 store the columns.
def table_for(cols, selected=0, row=None):
    rows = [0]*16
    rows[1], rows[3] = cols
    rows[4:8] = [(selected >> (4*j)) & 15 for j in range(4)]
    if row is not None:
        rows[8] = 4 | row
    return tuple(rows)


def ordered(table, v, x):
    pattern = v | (x << 2)
    addresses = (i ^ ((pattern >> (i//2)) & 1) for i in range(16))
    return tuple((a, table[a]) for a in addresses)


def effect(records):
    rows = [0]*16
    for a, mask in records:
        rows[a] |= mask
    return tuple(rows)


def reset(records):
    state = 0
    for pair in range(4):
        a, mask = records[2*pair]
        if a == 2*pair+1:
            state ^= (mask & 3) if pair < 2 else 1 << (pair-2)
    return state


def pack(entries):
    return sum(word << (4*j) for j, word in enumerate(entries))


def encode(records):
    table = effect(records)
    pattern = sum(int(records[2*i][0] == 2*i+1) << i for i in range(4))
    v, x = pattern & 3, pattern >> 2
    if table[15]:
        return pack(table)
    designated = records == ordered(table, v, x)
    if table[8] & 4:
        if not designated or v != (table[8] & 3):
            return pack(table)
    else:
        cols = table[1] & 3, table[3] & 3
        selected = pack(table[4:8])
        groups = defaultdict(list)
        for j, y in product(range(4), repeat=2):
            if (selected >> (4*j+y)) & 1:
                groups[y ^ linear(cols, j)].append(j | (y << 2))
        peak = max(map(len, groups.values()), default=0)
        if peak > 2:
            return pack(table)
        if not (designated and (selected >> (4*v+x)) & 1):
            if peak < 2:
                return pack(table)
            h = reset(records)
            pattern = groups[h][0] if groups[h] else h << 2
    return (1 << 64) | (pattern << 60) | pack(table[:15])


def decode(code):
    assert 0 <= code < 1 << 65
    return tuple((code >> (4*i)) & 15 for i in range(15)) + (
        0 if code >> 64 else (code >> 60) & 15,)


def addressed():
    cases = saturated = cleared = 0
    for cols in product(range(4), repeat=2):
        # All selector sets of size at most three, including overflows.
        for count in range(4):
            for positions in combinations(range(16), count):
                selected = sum(1 << i for i in positions)
                table = table_for(cols, selected)
                labels = [i % 4 ^ linear(cols, i//4) for i in positions]
                peak = max(labels.count(h) for h in range(4))
                saturated += peak == 2
                cleared += peak > 2
                messages, values = defaultdict(set), defaultdict(set)
                observed = set()
                for v, x in product(range(4), repeat=2):
                    records = ordered(table, v, x)
                    h = reset(records)
                    assert h == x ^ linear(cols, v)
                    code = encode(records)
                    assert decode(code) == table
                    hit = 4*v+x in positions
                    if hit:
                        observed.add(code)
                    assert bool(code >> 64) == (peak == 2 or (peak < 2 and hit))
                    messages[h].add(code)
                    values[code].add(h)
                if peak <= 2:
                    assert len(observed) == count
                else:
                    assert set(values) == {pack(table)}
                assert max(map(len, messages.values())) <= 2
                if peak != 2:
                    assert len(values[pack(table)]) == 4
                assert all(len(hs) == 1 for z, hs in values.items() if z >> 64)
                # A permutation outside the designated family for each value.
                for h in range(4):
                    records = list(ordered(table, 0, h))
                    records[9], records[11] = records[11], records[9]
                    code = encode(tuple(records))
                    assert reset(records) == h and code in messages[h]
                cases += 1
    assert (cases, saturated, cleared) == (11152, 4992, 256)
    print(f"Addressed: {cases} shared-mode tables, {saturated} saturated,"
          f" {cleared} cleared")
    separate = set()
    for v, x in product(range(4), repeat=2):
        table = table_for((3, 1), row=v)
        code = encode(ordered(table, v, x))
        assert decode(code) == table
        separate.add(code)
    assert len(separate) == 16
    repeated = tuple((0, i) for i in range(16))
    assert decode(encode(repeated)) == effect(repeated)
    print(f"Decoding: {len(separate)} distinct"
          " separate messages, 65-bit decoding checked")


def projected():
    def compare_word(u):
        return ((u & 1) ^ ((u >> 2) & 1) |
                ((((u >> 1) ^ (u >> 2) ^ (u >> 3)) & 1) << 1))

    lookup = {}
    for shift in range(32):
        for y in range(8):
            hits = [x for x in range(32) if x >> 2 == y and compare_word(x ^ shift) == 0]
            assert len(hits) == 1
            lookup[shift, y] = hits[0] ^ shift
    trials = 0
    for a, b in product(range(32), repeat=2):
        groups = [{lookup[u, y] for y in range(8) if not y >> j & 1}
                  for j, u in enumerate((0, a, b))]
        assert len(set.intersection(*groups)) == 1
        trials += 1
    bad = [x for x in range(32) if x & 7 == 0 and compare_word(x) == 0]
    assert bad == [0, 16]
    print(f"Projection: {trials} triples, wrong coordinates give {bad} instead of [0]")


def unknown_space():
    # Canonical row bases for every subspace of the four-bit cube.
    spaces = {}
    for j in range(5):
        for pivots in combinations(range(4), j):
            free = [(i, u) for i, p in enumerate(pivots)
                    for u in range(p+1, 4) if u not in pivots]
            for bits in range(1 << len(free)):
                basis = [1 << p for p in pivots]
                for b, (i, u) in enumerate(free):
                    basis[i] |= ((bits >> b) & 1) << u
                space = frozenset(linear(basis, v) for v in range(1 << j))
                assert len(space) == 1 << j and space not in spaces
                spaces[space] = basis
                for shift in range(16):
                    coords = {tuple((x ^ shift) >> p & 1 for p in pivots)
                              for x in space}
                    assert len(coords) == 1 << j
    for cols in product(range(16), repeat=4):
        span = frozenset(linear(cols, v) for v in range(16))
        assert span in spaces
    assert len(spaces) == 67
    print(f"Unknown spaces: {len(spaces)} unique bases, all 65536 generating tuples")


def rotate(v, B):
    out = 0
    for i in range(0, B, 2):
        a, b = v >> i & 1, v >> (i+1) & 1
        out |= (b | ((a ^ b) << 1)) << i
    return out


def orbits():
    trials = 0
    for B, t in ((2, 4), (4, 3)):
        K, M = 1 << B, 1 << t
        images = defaultdict(int)
        for cols in product(range(M), repeat=B):
            y = tuple(linear(cols, v) for v in range(K))
            orbit = [y]
            for _ in range(3):
                orbit.append(tuple(orbit[-1][rotate(v, B)] for v in range(K)))
            assert orbit[-1] == y
            assert len(set(orbit)) == (3 if any(cols) else 1)
            assert all(set(z) == set(y) for z in orbit)
            image = sum(1 << i for i in set(y))
            images[image] += 1
        for allowed in range(1, 1 << M, 2):
            passed = [im for im in images if im & allowed == im]
            count = sum(images[im] for im in passed)
            assert count % 3 == 1
            if max(im.bit_count() for im in passed)*2 < K:
                # Any assignment with two labels per value must collide.
                assert all(K//im.bit_count() >= 3 for im in passed)
            trials += 1
    # An explicit k=2 transcript. Distinct second bits split each coset
    # when the map has rank one and its kernel changes the first bit.
    removed = 0
    for a in range(8):
        for b in range(8):
            shifts = [linear((a, b), v) for v in range(4)]
            for allowed in range(1, 256, 2):
                counts = [0, 0]
                for cols in product(range(8), repeat=2):
                    hs = [linear(cols, v) ^ shifts[v] for v in range(4)]
                    if all((allowed >> h) & 1 for h in hs):
                        counts[0] += 1
                        codes = {(h, v & 1) for v, h in enumerate(hs)}
                        counts[1] += len(codes) < 4
                assert counts[0] % 3 == 1
                if counts[1] % 3 != 1:
                    removed += 1
                    assert any(allowed >> h & 1 for h in range(1, 8))
    assert removed > 0
    # Nonuniform answers at the same value invalidate the orbit count.
    wrong = sum(linear(cols, 3) == 0 for cols in product(range(2), repeat=2))
    assert wrong == 2
    print(f"Orbits: {trials} acceptance sets, 8192 shifted tests,"
          f" order-dependent control gives {wrong} modulo three")


def subsets(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s-1) & mask


def noisy():
    # Three rows, two orientations per row. Only the aligned orientation
    # is mandatory. The other reply can vary within one reset value.
    trials = 0
    for a, b in product(range(2), repeat=2):
        offsets = (0, a, b)
        good = sum(1 << (2*i+u) for i, u in enumerate(offsets))
        for labels in product(range(2), repeat=6):
            codes = [(v ^ offsets[i], labels[2*i+v]) for i in range(3)
                     for v in range(2)]
            hits = []
            for part in range(64):
                hits.append(any(i//2 != j//2 and codes[i] == codes[j]
                                for i, j in combinations(range(6), 2)
                                if (part >> i) & (part >> j) & 1))
            for extra in subsets(63 ^ good):
                accepted = good | extra
                signed = sum((-1)**((s ^ r).bit_count()) * hits[r]
                             for s in subsets(accepted) for r in subsets(s))
                assert signed == hits[accepted] == 1
                trials += 1
    print(f"Noisy comparisons: {trials} signed counts with arbitrary extra hits")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    moments()
    coverage()
    interpolation()
    addressed()
    projected()
    unknown_space()
    orbits()
    noisy()
