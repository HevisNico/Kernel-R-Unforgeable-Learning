"""Exact finite checks for candidate-first output length. Nicolas Breuillaud.

Run with Python 3.10+ and assertions enabled. The inverse uses the same
quadratic tower and projected output as the companion exposure calculations.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt

from check_exposure import projected_inverse, span, trees


def equal_columns():
    """Enumerate both experiments, including empty and heavy fibres."""
    n, k, r, h = 8, 5, 8, 2
    m, q = k+h, 1 << r
    a = ((m-1)//(h-1)).bit_length()-1
    assert (h-1)*(1 << a) < m
    size = 1 << n
    for name, f in (("identity", list(range(size))),
                    ("unbalanced", [0 if x % 4 == 0 else x for x in range(size)]),
                    ("constant", [0]*size)):
        real = independent = heavy = empty = 0
        for prefix in range(1 << (n-m)):
            face = range(prefix << m, (prefix+1) << m)
            for y in range(q):
                rows = [x for x in face if f[x] == y]
                empty += int(not rows)
                if len(rows) > a:
                    heavy += 1
                    accepted = list(face)
                else:
                    # Even an empty list has equal columns.
                    columns = [tuple(x >> i & 1 for x in rows) for i in range(m)]
                    col, count = Counter(columns).most_common(1)[0]
                    assert count >= h
                    bits = [i for i in range(m) if columns[i] == col][:h]
                    accepted = [x for x in face
                                if len({x >> i & 1 for i in bits}) == 1]
                    assert len(accepted)*(1 << (h-1)) == len(face)
                real += sum(f[x] == y for x in accepted)
                independent += len(accepted)
        cost = F(heavy, q << (n-m))
        gap = F(real, size) - F(independent, size*q)
        assert real == size
        assert cost <= F(1 << m, q*(a+1))
        assert gap == (1-cost)*(1-F(2, 1 << h))
        assert gap >= 1-F(2, 1 << h)-F(1 << m, q*(a+1))
        print(f"columns {name}: empty {empty}, heavy {heavy}, "
              f"true {real}/{size}, advantage {gap}")


def suffix_maximum():
    """A fixed prefix leaves three bits and a one-query labelled suffix."""
    n, K, k, q = 4, 3, 2, 4
    M = 1 << K
    domain = tuple(range(M))
    f = projected_inverse(n, 2)
    labels = [tuple(i for leaf, flag in zip(tree, flags) if flag for i in leaf)
              for tree in trees(domain, tuple(range(K)), k)
              for flags in product((0, 1), repeat=2)]
    assert len(labels) == 12
    compared = 0
    for J in combinations(range(n), K):
        directions = span([1 << i for i in J])
        for y in range(q):
            maxima = []
            for x in range(1 << n):
                values = [q*int(f[x ^ v] == y)-1 for v in directions]
                best = max(abs(sum(values[i] for i in mask)) for mask in labels)
                maxima.append(best)
            for x in range(1 << n):
                assert all(maxima[x] == maxima[x ^ v] for v in directions)
                compared += len(directions)
    print(f"suffixes: {len(labels)} labelled trees, {compared} translated comparisons")


def weighted_moments():
    """Compare weighted symbol counts with exact centred binomial moments."""
    n, K, q = 16, 3, 4
    vertices = span([4, 8, 16])
    f = projected_inverse(n, 2)
    tables = [tuple(f[x ^ v] for v in vertices) for x in range(1 << n)]
    checks = 0
    for tree in trees(tuple(range(8)), (0, 1, 2), 2):
        for flags in product((0, 1), repeat=2):
            mask = [i for leaf, keep in zip(tree, flags) if keep for i in leaf]
            h = len(mask)
            for y in range(q):
                values = [q*sum(z[i] == y for i in mask)-h for z in tables]
                for t in (1, 2):
                    observed = F(sum(v**(2*t) for v in values), len(values)*q**(2*t))
                    ideal = F(sum(comb(h, j)*(q-1)**(h-j)*(q*j-h)**(2*t)
                                  for j in range(h+1)), q**(h+2*t))
                    beta = F(4*t-1, 1 << (n//2)) + F(2*t, 1 << n)
                    assert abs(observed - ideal) <= h**(2*t)*beta
                    assert ideal <= (11*t*F(1 << K, q))**t
                    checks += 1
    print(f"weighted symbols: {checks} exact comparisons at 16 bits")


def collision_moments():
    """Evaluate every independent colour table and every ordered edge tuple."""
    N, q = 4, 4
    edges = [(i, j) for i in range(N) for j in range(N) if i != j]
    tables = list(product(range(q), repeat=N))
    vectors = [tuple(q*int(z[i] == z[j])-1 for z in tables) for i, j in edges]
    sums = list(map(sum, zip(*vectors)))
    for t in (1, 2):
        total = leaves = count = 0
        for ids in product(range(len(edges)), repeat=2*t):
            degrees = Counter(i for j in ids for i in edges[j])
            values = [1]*len(tables)
            for i in ids:
                values = [x*y for x, y in zip(values, vectors[i])]
            mass = sum(values)
            if 1 in degrees.values():
                leaves += 1
                assert mass == 0
            else:
                v = len(degrees)
                assert v <= 2*t
                # Square both sides to avoid a square root when v is odd.
                assert mass**2*q**v <= ((2*q)**(2*t)*len(tables))**2
            total += mass
            count += 1
        assert total == sum(s**(2*t) for s in sums)
        moment = F(total, len(tables)*q**(2*t))
        print(f"collisions t={t}: {count} tuples, {leaves} with leaves, moment {moment}")


def static_example():
    """One coordinate of a vectorial bent function in dual binary bases."""
    f = [((z >> 4) & (z & 15)).bit_count() % 2 for z in range(256)]
    static = []
    for i, j in combinations(range(8), 2):
        subspace = span([1 << i, 1 << j])
        hist = [sum(f[x ^ u] for u in subspace) for x in range(256)]
        assert F(sum((2*c-4)**2 for c in hist), 256*16) == F(1, 4)
        static.append(F(sum(abs(c-2) for c in hist), 256*4))
    win = 0
    for x in range(16):
        hidden = sorted(range(4), key=lambda i: x >> i & 1)[:2]
        V = span([1 << i for i in hidden])
        win += sum(abs(sum(f[16*x+(y ^ v)] for v in V)-2) for y in range(16))
    adaptive = F(win, 256*4)
    assert max(static) == F(1, 4) and adaptive == F(11, 32)
    print(f"inner product: {len(static)} fixed pairs, max TV {max(static)}, "
          f"adaptive strategy TV {adaptive}")


def parameters():
    """Integer checks at the upper endpoint and at intermediate dimensions."""
    count = 0
    for d in (24, 32, 48, 64, 96, 128, 256, 512):
        n = 1 << d
        top = isqrt(n//(256*d))
        for k in sorted({d//2, d, isqrt(top*d), top}):
            if k > top:
                continue
            g = (2*(k+2)-1).bit_length()
            t = (k+2*d)*d
            L = 1 << ((t-1)//g).bit_length()
            K = k + L.bit_length()-1
            assert t <= L*g < 2*t
            assert K <= k+2*d and K <= n and K*d <= t
            assert (K+k)*t <= n//4
            assert 4*t < 1 << d and d+2 < n//4
            assert k >= (g-1).bit_length()
            count += 1
    print(f"parameter budgets: {count} integer checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    equal_columns()
    suffix_maximum()
    weighted_moments()
    collision_moments()
    static_example()
    parameters()
    print("All checks passed.")
