"""Checks for the observation protocols on pages 17 and 19-27. No packages."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, fsum, isclose, log2

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")


def entropy(count):
    n = sum(count.values())
    return fsum(x/n*log2(n/x) for x in count.values())


def coordination():
    # The seeds are three independent fair bits. Use all balanced outputs.
    vectors = []
    for ones in combinations(range(8), 4):
        old = 1.0
        increments = []
        for j in (1, 2, 3):
            count = Counter((x % (1 << j), x in ones) for x in range(8))
            now = entropy(count) - j
            increments.append(old - now)
            old = now
        assert min(increments) >= -1e-12
        vectors.append((set(ones), increments))
    for (a, v), (b, w) in combinations(vectors, 2):
        tv = 0.5*sum(abs(x-y) for x, y in zip(v, w))
        assert tv <= entropy(Counter(x in (a ^ b) for x in range(8))) + 1e-12
    print("Pairs of balanced local actions                ", comb(len(vectors), 2))


def conditional_parities():
    # Use the eight-coordinate affine code on F_2^3, dual distance four.
    code = [sum((b ^ ((i & u).bit_count() & 1)) << i for i in range(8))
            for u, b in product(range(8), range(2))]
    masses = [sum(31**(8-(x ^ w).bit_count()) for w in code) for x in range(256)]
    full = sum(masses)
    tests = 0
    worst = Q(0)
    for mask in range(256):
        a = mask.bit_count()
        if a > 3:
            continue
        observed = {x & mask for x in range(256)}
        counts = {p: [0]*256 for p in observed}
        for x, val in enumerate(masses):
            counts[x & mask][x & ~mask] += val
        for row in counts.values():
            # Unnormalized Walsh transform of each conditioned measure.
            for j in range(8):
                step = 1 << j
                for i in range(256):
                    if i & step == 0:
                        row[i], row[i+step] = row[i]+row[i+step], row[i]-row[i+step]
            assert row[0] * (1 << a) == full
            for u in range(1, 256):
                if u & mask:
                    continue
                assert abs(row[u]) * 16**4 <= row[0] * 15**4
                worst = max(worst, Q(abs(row[u]), row[0]))
                tests += 1
    assert worst == Q(15, 16)**4
    print("Conditional parity comparisons                 ", tests)
    print("Largest conditional bias                       ", worst)


def windows():
    # Memory d=2. A single bit in each track and an innovation with odd mass 1/8.
    # Enumerate up to five frames without assuming the reversal formula.
    # A complete residue uses bits j from frames s+j for j=0,1,2.
    for length in (2, 3, 4, 5):
        def mass(path):
            weight = 1
            for s in range(length-2):
                parity = (path[s] ^ (path[s+1] >> 1) ^ (path[s+2] >> 2)) & 1
                weight *= 1 if parity else 7
            return weight

        paths = {p: mass(p) for p in product(range(8), repeat=length)}
        total = sum(paths.values())
        observed = fsum(v/total*log2(v/paths[p[::-1]]) for p, v in paths.items())
        assert isclose(observed, (length-2)*3/8*log2(7), abs_tol=1e-12)
        for mask in range(1 << length):
            if mask & (mask >> 1) & (mask >> 2):
                continue
            table = Counter()
            take = [i for i in range(length) if mask >> i & 1]
            for p, v in paths.items():
                table[tuple(p[i] for i in take)] += v
            assert len(table) == 8**len(take) and len(set(table.values())) == 1

    # A single diagonal with three two-bit words. Its parity-biased residual
    # distinguishes direction, yet observing any one site of one word hides it.
    for thin in range(3):
        for bit in (0, 1):
            table = Counter()
            for a, b, c in product(range(4), repeat=3):
                pattern = [a, b, c]
                pattern[thin] = pattern[thin] >> bit & 1
                table[tuple(pattern)] += 1 if (a ^ b ^ c).bit_count() % 2 else 31
            assert len(table) == 32 and len(set(table.values())) == 1
    print("Path reversals, lengths 2 to 5                 ", sum(8**j for j in range(2, 6)))
    print("Thin-word panels on one diagonal               ", 6*32)


def elimination(rows):
    a = [list(map(Q, row)) for row in rows]
    pivots = []
    for j in range(len(a[0])):
        i = len(pivots)
        lead = next((h for h in range(i, len(a)) if a[h][j]), None)
        if lead is None:
            continue
        a[lead], a[i] = a[i], a[lead]
        a[i] = [x/a[i][j] for x in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                a[k] = [u-a[k][j]*v for u, v in zip(a[k], a[i])]
        pivots.append(j)
    return a, pivots


def inverse(a):
    rows = [list(row) + [int(i == j) for j in range(len(a))] for i, row in enumerate(a)]
    reduced, pivots = elimination(rows)
    assert pivots == list(range(len(a)))
    return [row[len(a):] for row in reduced]


def transpose(a):
    return [list(col) for col in zip(*a)]


def mul(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def select(a, i, j):
    return [[a[x][y] for y in j] for x in i]


def cross_tables():
    # Exhaustively compare archives of two anonymous rows, n=3.
    words = list(product((-1, 1), repeat=3))
    archives = Counter()
    certified = []
    for rows in combinations_with_replacement(product(words, repeat=2), 2):
        x, y = zip(*rows)
        a = mul(transpose(x), y)
        signature = tuple(map(sum, zip(*x))) + tuple(map(sum, zip(*y))) + sum(map(tuple, a), ())
        archives[signature] += 1
        if x[0] != x[1] and any(u == v for u, v in zip(*x)) and y[0] != y[1] and any(
                u == v for u, v in zip(*y)):
            certified.append(signature)
    assert all(archives[key] == 1 for key in certified)
    assert len(certified) == 1152
    print("Two-frame archives, full-rank unique cases     ", len(certified))


def recover_triples(x, y, z):
    # Only the following moments and sums are used after this point.
    pair = mul(transpose(x), y)
    sums = list(map(sum, zip(*x)))
    triple = [mul(transpose(x), [[b*t for t in row] for b, row in zip(col, y)])
              for col in transpose(z)]
    i = elimination(transpose(pair))[1]
    j = elimination(pair)[1]
    m = len(i)
    assert m == len(x) == len(j)
    inv = inverse(select(pair, i, j))
    ops = [mul(select(tab, i, j), inv) for tab in triple]
    # Enumerate small sign representatives to check the joint eigenspaces.
    lines = []
    for tail in product((-1, 1), repeat=m-1):
        col = [1] + list(tail)
        tags = []
        for op in ops:
            v = [sum(a*b for a, b in zip(row, col)) for row in op]
            if v[0] not in (-1, 1) or v != [v[0]*b for b in col]:
                break
            tags.append(v[0])
        else:
            lines.append((col, tags))
    assert len(lines) == m
    xi = transpose([col for col, _ in lines])
    signs = mul(inverse(xi), [[sums[h]] for h in i])
    assert all(v[0] in (-1, 1) for v in signs)
    xi = [[a*b[0] for a, b in zip(row, signs)] for row in xi]
    yy = mul(inverse(xi), [pair[h] for h in i])
    yj = select(yy, range(m), j)
    xx = transpose(mul(select(pair, range(len(pair)), j), inverse(yj)))
    zz = [tags for _, tags in lines]
    assert sorted(zip(xx, yy, zz)) == sorted(zip(x, y, z))


def tensor():
    from random import Random
    rng = Random(125)
    for count in range(1, 7):
        def matrix():
            return [[rng.choice((-1, 1)) for _ in range(9)] for _ in range(count)]
        tested = 0
        while tested < 10:
            x, y, z = matrix(), matrix(), matrix()
            if min(len(elimination(a)[1]) for a in (x, y)) != count:
                continue
            if len(set(map(tuple, z))) != count:
                continue
            recover_triples(x, y, z)
            tested += 1
    print("Three-frame rational reconstructions           ", 60)


def parameters():
    # 1.415 is an upper bound on sqrt(2). H2(1/d) < a/b iff
    # d^(bd) < 2^(ad) * (d-1)^(b(d-1)).
    assert Q(1415, 1000)**2 > 2
    assert ((8 + 5*Q(1415, 1000))/16)**64 < Q(1, 32)
    for d, a, b in ((16, 3, 8), (25, 1, 4), (32, 21, 100)):
        assert d**(b*d) < 2**(a*d) * (d-1)**(b*(d-1))
    print("Spectral and binary entropy inequalities        verified")


if __name__ == "__main__":
    coordination()
    conditional_parities()
    windows()
    cross_tables()
    tensor()
    parameters()
    print("All checks passed.")
