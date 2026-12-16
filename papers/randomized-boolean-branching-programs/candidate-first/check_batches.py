"""Exact finite checks for the parity-query note. Uses only Python's standard library."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def rank(xs):
    pivots = {}
    for x in xs:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def parity(x):
    return x.bit_count() & 1


def flat_unions():
    """Generate unions, including unions with no common period, in four bits."""
    pts = range(16)
    counts, aperiodic = [], []
    for s in (1, 2, 3):
        flats = set()
        for basis in combinations(range(1, 16), s):
            if rank(basis) != s:
                continue
            space = [0]
            for v in basis:
                space += [x ^ v for x in space]
            for a in pts:
                flats.add(sum(1 << (x ^ a) for x in space))
        unions = {0}
        for flat in flats:
            unions.update([u | flat for u in unions])
        trivial = 0
        for u in unions:
            xs = [i for i in pts if u >> i & 1]
            r = rank(x | 16 for x in xs)
            assert r * (1 << s) <= (s + 1) * len(xs)
            if u in flats:
                assert r == s + 1
            if xs and all(any(not (u >> (x ^ d) & 1) for x in xs) for d in range(1, 16)):
                trivial += 1
        counts.append(len(unions))
        aperiodic.append(trivial)
    assert aperiodic[1] > 0
    print(f"Flat unions in four bits: {counts}, with trivial periods: {aperiodic}")


def quotient_steps():
    """Check that each quotient collision raises the nullity on the enlarged set."""
    checks = strict = 0
    sets = list(combinations(range(6), 2))
    for cols in product(range(4), repeat=6):
        for i, j in sets:
            a, b = cols[i], cols[j]
            old = rank((a, b))
            sums = {0, a, b, a ^ b}
            other = [r for r in range(6) if r not in (i, j)]
            for u, v in combinations(other, 2):
                if cols[u] ^ cols[v] not in sums:
                    continue
                new = rank((a, b, cols[u], cols[v]))
                assert 4 - new >= 2 - old + 1
                checks += 1
                strict += new == old
    print(f"Quotient collisions: {checks}, raising nullity by two: {strict}")


def nullity(v, q, s):
    """Probability via counting all matrices of each possible rank."""
    count = 0
    for r in range(v - s + 1):
        a = b = 1
        for j in range(r):
            a *= (2**q - 2**j) * (2**v - 2**j)
            b *= 2**r - 2**j
        assert a % b == 0
        count += a // b
    return F(count, 2 ** (q * v))


def random_tables():
    """Check conditional independence with shared columns by exact counting."""
    shared_cases = 0
    for v in (2, 3):
        for q in (v, v + 1):
            for w in range(v):
                columns = range(1 << q)
                hist = [Counter() for _ in range(v)]
                for shared in product(columns, repeat=w):
                    ranks = Counter(rank(shared + ext)
                                    for ext in product(columns, repeat=v - w))
                    for s in range(1, v + 1):
                        count = sum(ranks[i] for i in range(v - s + 1))
                        hist[s - 1][rank(shared), count] += 1
                        shared_cases += 1
                for s, bins in enumerate(hist, 1):
                    assert len({c for r, c in bins if r == w}) == 1
                    p = nullity(v, q, s)
                    assert sum(n * c for (r, c), n in bins.items()) == p * 2**(q * v)
                    joint = F(sum(n * c * c for (r, c), n in bins.items()),
                              2**(q * (2 * v - w)))
                    theta = F(sum(n for (r, c), n in bins.items() if r < w), 2**(w*q))
                    assert joint <= theta + p * p / (1 - theta)
                    if w == 0:
                        assert joint == p * p
    # Two independent 2-by-4 tables, all halves, and exact first/second moments.
    halves = list(combinations(range(4), 2))
    masks = []
    for cols in product(range(4), repeat=4):
        masks.append(sum((rank((cols[i], cols[j])) < 2) << a
                         for a, (i, j) in enumerate(halves)))
    hist = Counter((a & b).bit_count() for a in masks for b in masks)
    total = sum(hist.values())
    p = nullity(2, 2, 1)
    assert sum(i * n for i, n in hist.items()) == len(halves) * p**2 * total
    second = F(0)
    for i, j in product(range(len(halves)), repeat=2):
        pair = F(sum((a >> i & 1) * (a >> j & 1) for a in masks), len(masks))
        second += pair**2
    assert sum(i * i * n for i, n in hist.items()) == second * total
    print(f"Shared-column checks: {shared_cases}, pairs of tables: {total}, "
          f"common half probability: {F(total - hist[0], total)}, second moment: {second}")


def trees():
    """Variable depth, two choices of leaf labels and a full set of linear queries."""
    xs = range(16)
    choices = [(0, z, z) for z in range(2)]
    choices += list(product(range(1, 16), range(2), range(2)))
    maps = variable = cutoffs = 0
    for root in range(1, 16):
        sides = [[x for x in xs if parity(x & root) == z] for z in range(2)]
        for left, right in product(choices, repeat=2):
            paths = []
            values = [None] * 16
            steps = [0] * 16
            for side, (row, a, b) in zip(sides, (left, right)):
                for z in range(2 if row else 1):
                    members = [x for x in side if parity(x & row) == z]
                    if not members:
                        continue
                    assert len(members) == 2 ** (4 - rank((root, row)))
                    label = (a, b)[z]
                    depth = 1 + bool(row)
                    paths.append((depth, label, len(members)))
                    for x in members:
                        assert values[x] is None
                        values[x] = label
                        steps[x] = depth
            assert None not in values
            assert sum(steps) == sum(d * size for d, y, size in paths)
            assert sum(steps) == sum(sum(t > d for t in steps) for d in (0, 1))
            variable += min(steps) != max(steps)
            for d in (1, 2):
                count = Counter(y for length, y, size in paths if length <= d)
                assert sum(count.values()) <= 2**d
                for cap in (1, 2):
                    heavy = {y for y in count if count[y] > cap}
                    assert len(heavy) * (cap + 1) <= 2**d
                    covered = sum(y in heavy or t <= d for y, t in zip(values, steps))
                    light = sum(size for t, y, size in paths if t <= d and y not in heavy)
                    assert covered == light + sum(y in heavy for y in values)
                    cutoffs += 1
            maps += 1
    print(f"Parity trees: {maps}, variable depth: {variable}, path cutoffs: {cutoffs}")


def suffixes():
    """All four-bit first queries, prefix faces, one-bit continuations and labels."""
    xs = range(16)
    tables = list(product(xs, range(2)))
    vals = [[parity(x & a) ^ c for x in xs] for a, c in tables]
    variances = uneven = balanced = 0
    for g in range(1, 16):
        groups = [parity(x & g) for x in xs]
        good = []
        for i in range(2):
            good.append([sum(value[x] for x in xs if groups[x] == i) == 4 for value in vals])
        for a, b in product(range(len(vals)), repeat=2):
            if good[0][a] and good[1][b]:
                assert sum(vals[b if groups[x] else a][x] for x in xs) == 8
                balanced += 1
        for pos, query in product(range(4), repeat=2):
            if pos == query:
                continue
            for answer, mask, y in product(range(2), range(4), range(2)):
                accepted = [x for x in xs if (x >> pos & 1) == answer
                            and (mask >> (x >> query & 1) & 1)]
                sizes = []
                for i in range(2):
                    piece = [x for x in accepted if groups[x] == i]
                    sizes.append(len(piece))
                    counts = [sum(v[x] == y for x in piece) for v in vals]
                    size = len(piece)
                    assert 2 * sum(counts) == size * len(vals)
                    assert sum((2 * c - size)**2 for c in counts) == size * len(vals)
                    variances += 1
                assert sum(sizes) == len(accepted)
                uneven += sizes[0] != sizes[1]
    print(f"Group variances: {variances}, unequal group sizes: {uneven}, "
          f"conditionally balanced maps: {balanced}")


if __name__ == "__main__":
    flat_unions()
    quotient_steps()
    random_tables()
    trees()
    suffixes()
