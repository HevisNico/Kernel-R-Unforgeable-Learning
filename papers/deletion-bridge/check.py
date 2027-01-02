"""Finite integer and rational identities, using only the Python standard library."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import acos, comb, pi
from collections import defaultdict

# Three equiprobable rows in dimension two. J is the negative Hessian.
X = [(2, -1), (-1, 3), (-1, -2)]
J = [(-3, 1, 1, -2), (-2, -1, -1, -4), (-1, 0, 0, -3)]


def plus(*vs):
    return tuple(map(sum, zip(*vs)))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def apply(a, x):
    return (a[0]*x[0]+a[1]*x[1], a[2]*x[0]+a[3]*x[1])


def outer(x, y):
    return tuple(a*b for a in x for b in y)


def scale(c, x):
    return tuple(c*t for t in x)


def covariances(b):
    h = scale(Q(-1, 3), plus(*J))
    w = [plus(j, h) for j in J]
    p = scale(Q(1, 3), plus(*(outer(apply(h, x), apply(h, x)) for x in X)))
    pairs = [(apply(a, y), apply(c, x)) for a, x in zip(w, X) for c, y in zip(w, X)]
    d = scale(Q(1, 9), plus(*(outer(v, v) for v, _ in pairs)))
    c = scale(Q(1, 9), plus(*(outer(v, z) for v, z in pairs)))
    return (plus(scale(b, p), scale(2, d)),
            plus(scale(Q(1, b*(b-1)), plus(d, c)), scale(Q(1, b*b), d)))


def leading_term(left, right, s):
    # B^2 times the reindexed order-two coefficient, before centering.
    g = plus(*(X[j] for j in left[:s]))
    r = plus(*(X[j] for j in left[s:]))
    a = plus(*(J[j] for j in left[s:]))
    c = plus(*(J[j] for j in right[:s]))
    return minus(apply(a, g), apply(c, r))


def enumerate_pairs(b):
    rows = list(product(range(3), repeat=b))
    records = defaultdict(list)
    by_right = defaultdict(list)
    for left, right in product(rows, repeat=2):
        v = sum((leading_term(left, right, s) for s in range(1, b)), ())
        by_right[right].append(v)
        records[tuple(sorted(left)), tuple(sorted(right))].append(v)
    # This implies the lag-one cross terms vanish, also for the projection.
    assert all(not any(plus(*vs)) for vs in by_right.values())
    size = len(rows)**2
    raw = scale(Q(1, size), plus(*(outer(t, t) for vs in records.values() for t in vs)))
    logged = scale(Q(1, size), plus(*(scale(Q(1, len(vs)), outer(plus(*vs), plus(*vs)))
                                     for vs in records.values())))
    v, u = covariances(b)
    for s, t in product(range(1, b), repeat=2):
        k = min(s, t)*(b-max(s, t))
        g = s*(b-s)*t*(b-t)
        for actual, expected in ((raw, scale(k, v)), (logged, scale(g, u))):
            assert tuple(actual[(2*s-2+i)*2*(b-1)+2*t-2+j]
                         for i, j in product(range(2), repeat=2)) == expected
    print(f"B={b}: {size} ordered batch pairs, {len(records)} logs, all 2x2 blocks exact")


def projection_bound(b):
    # Discrete Dirichlet second difference inverts K/B.
    g = [s*(b-s) for s in range(b+1)]
    for s in range(1, b):
        assert 2*g[s]-g[s-1]-g[s+1] == 2
    assert 2*Q(sum(g), b) == Q(b*b-1, 3)
    r = Q(3*b-1, 2*b*b)
    assert Q(b*b-1, 3)*r/(b-1) < 1
    print(f"B={b:3d}: one-row limiting error lower bound {acos(float(r)**.5)/pi:.6f}")


def cyclic(b):
    # Positions of partial sums stand for distinct ranks.
    for ranks in permutations(range(b)):
        assert sorted(sum(j > i for j in ranks) for i in ranks) == list(range(b))


def short_mean(b):
    # Condition on the number of plus signs. Enumerate which sign moved.
    risk = Q(0)
    for count in range(b+1):
        outcomes = [2*count-b-x for x in [1]*count+[-1]*(b-count)]
        assert all(outcomes)
        positives = sum(x>0 for x in outcomes)
        risk += Q(comb(b, count)*min(positives, b-positives), b*2**b)
    assert risk == Q(comb(b, b//2), 2**(b+1))
    print(f"B={b:3d}: actual last mean, binary rows, limit {float(risk):.6f}")


if __name__ == "__main__":
    for width in (2, 3, 4):
        enumerate_pairs(width)
    for width in (2, 4, 8, 16, 32, 64, 128):
        projection_bound(width)
    for width in range(2, 9):
        cyclic(width)
    print("Cyclic rank identity through width 8: OK")
    for width in (2, 4, 8, 32, 128):
        short_mean(width)
