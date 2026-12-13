"""Exact rational checks for the simultaneous rounding lemma on page 13."""
from fractions import Fraction as Q
from math import ceil
from random import Random
from itertools import product


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def apply_matrix(A, x):
    return tuple(sum(a * b for a, b in zip(row, x)) for row in A)


def combine(S, w):
    return tuple(sum(z * t for z, t in zip(col, w)) for col in zip(*S))


def coordinates(V, y):
    # Return coordinates in the independent columns, or None outside their span.
    L = [list(map(Q, row)) for row in zip(*V, y)]
    for j in range(len(V)):
        i = next(i for i in range(j, len(y)) if L[i][j])
        L[i], L[j] = (L[j], L[i])
        L[j] = [x / L[j][j] for x in L[j]]
        for i in range(len(y)):
            if i != j:
                L[i] = [x - L[i][j] * z for x, z in zip(L[i], L[j])]
    if any(row[-1] for row in L[len(V):]):
        return None
    return [row[-1] for row in L[:len(V)]]


def trial(rng, d, rank):
    # Affine weights can have either sign. The final pivot mixtures must be convex.
    S = []
    Y = []
    V = []
    pivots = []
    for i in range(2 * d + 3):
        m = rng.randrange(2, 7)
        points = [tuple(rng.randrange(2) for _ in range(m)) for h in range(rng.randrange(2, 6))]
        A = [[rng.randrange(-7, 8) if q < rank else 0 for j in range(m)] for q in range(d)]
        w = [Q(rng.randrange(-4, 6), rng.randrange(2, 7)) for j in points[1:]]
        w.append(1 - sum(w))
        S.append([apply_matrix(A, a) for a in points])
        Y.append(apply_matrix(A, combine(points, w)))
        if len(V) < d:
            for a in S[i][1:]:
                v = difference(a, S[i][0])
                if coordinates(V, v) is None:
                    pivots.append((i, a))
                    V.append(v)
                    Y[i] = S[i][0]
                    break
    base = [t[0] for t in S]
    offset = combine([difference(a, b) for a, b in zip(Y, base)], [1] * len(Y))
    alpha = coordinates(V, offset)
    assert alpha is not None
    for (i, u), a in zip(pivots, alpha):
        weight = ceil(a) - a
        assert 0 <= weight < 1
        Y[i] = combine([S[i][0], u], [1 - weight, weight])
    assert all(t.denominator == 1 for t in combine(Y, [1] * len(Y)))
    return len(V)


def test_exemptions():
    # Two clauses, three blocks and one optional grant per column.
    checks = 0
    clauses = [(x, y) for x in (-1, 1) for y in (-2, 2)] + [(1, 1), (-1, -1)]
    for f in product(clauses, repeat=2):
        for bit in (0, 1):

            def ok(c, z):
                return any((bit, z)[abs(u) - 1] == (u > 0) for u in c)

            sat = any(all(ok(c, z) for c in f) for z in (0, 1))
            feasible = False
            for grants in product(range(4), repeat=2):
                assert set(range(1, 4)) - set(grants)
                works = all(
                    any(all(ok(c, z) or grants[j] == i for j, c in enumerate(f))
                        for z in (0, 1))
                    for i in (1, 2, 3)
                )
                assert not works or sat
                feasible |= works
                checks += 1
            assert feasible == sat
    print('Grant schedules checked', checks)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    test_exemptions()
    rng = Random(311)
    tests = [trial(rng, d, r) for d in range(1, 7) for r in range(d + 1) for _ in range(20)]
    print('Exact simultaneous adjustments', len(tests), 'ranks', sorted(set(tests)))
