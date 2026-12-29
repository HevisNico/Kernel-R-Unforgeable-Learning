"""Exact projections at candidate poles of the fourth pooled moment."""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, prod

RATES = tuple(F(1, p) for p in (2, 3, 5, 7))


def orientations(base):
    for directions in product((1, -1), repeat=len(base)):
        yield tuple(e[::d] for e, d in zip(base, directions))


def projection_nonzero(values, q, subset, n):
    """Apply I-J on the subset and J elsewhere, clearing factors of q."""
    a = values.copy()
    for i in range(n):
        step = q**(n-1-i)
        for offset in range(0, len(a), q*step):
            for start in range(offset, offset+step):
                block = range(start, start+q*step, step)
                total = sum(a[j] for j in block)
                for j in block:
                    a[j] = q*a[j]-total if i in subset else total
    return any(a)


def poles(edges, q, kernel, full_only=False):
    """Uniform states, conditional sign mean kernel(x,z), fresh emissions.

    At each non-edge candidate b project B + A R(1/b) A directly.
    Here B is half the conditional second moment of one frame total.
    """
    assert all(sum(kernel(i, j) for j in range(q)) ==
               sum(kernel(j, i) for j in range(q)) == 0 for i in range(q))
    n = 1+max(max(e) for e in edges)
    rates = [RATES[i]*RATES[j] for i, j in edges]
    mean = [[kernel(x[i], x[j]) for i, j in edges] for x in product(range(q), repeat=n)]
    a = [sum(row) for row in mean]
    twice_b = [len(edges)+u*u-sum(t*t for t in row) for row, u in zip(mean, a)]
    active = set()
    for size in range(n if full_only else 1, n+1):
        for subset in combinations(range(n), size):
            b = prod(RATES[i] for i in subset)
            if b in rates:
                continue
            coeff = [r/(b-r) for r in rates]
            d = lcm(*(c.denominator for c in coeff))
            weights = [int(d*c) for c in coeff]
            values = [d*y+2*u*sum(w*t for w, t in zip(weights, row))
                      for y, u, row in zip(twice_b, a, mean)]
            if projection_nonzero(values, q, subset, n):
                active.add(b)
    return rates, active, not projection_nonzero(twice_b, q, tuple(range(n)), n)


def is_claw(rates, active):
    triangle = {prod(r**z for r, z in zip(rates, powers))
                for powers in product((-1, 0, 1), repeat=3)}
    candidates = [b for b in active if b*b not in triangle]
    ratios = {r/s for r in rates for s in rates if r != s}
    products = {r*s for r, s in combinations(rates, 2)}
    return any(b/c in ratios or b*b/c in products
               for b in candidates for c in candidates if b != c)


def skew(x, y):
    return (0, 1, -1)[(x-y) % 3]


def disjoint(x, y):
    return (1, -1, 0, 0)[x]*(0, 0, 1, -1)[y]


def different(x, y):
    return (-1)**(x//2+y % 2)


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled."
    complete = tuple(combinations(range(4), 2))
    zeros = 0
    for edges in orientations(complete):
        _, active, vanished = poles(edges, 3, skew, full_only=True)
        assert active == {prod(RATES)}
        zeros += vanished
    assert zeros == 16
    print(f"Skew K4. Static four-site cancellations in B: {zeros}/64.")
    print("Four-site pole recovered in all 64 orientations.")

    claw = ((0, 1), (0, 2), (0, 3))
    triangle = ((0, 1), (1, 2), (2, 0))
    exceptional = 0
    for q, kernel in ((3, skew), (4, disjoint), (4, different)):
        for base in (claw, triangle):
            for edges in orientations(base):
                rates, active, _ = poles(edges, q, kernel)
                assert is_claw(rates, active) == (base == claw)
                if base == claw and kernel == disjoint:
                    same = [(i, j) for i, j in combinations(range(3), 2)
                            if (edges[i][0] == 0) == (edges[j][0] == 0)]
                    if len(same) == 1:
                        i, j = same[0]
                        p = rates[i]*rates[j]
                        assert {p/RATES[0], p/RATES[0]**2} <= active
                        exceptional += 1
    assert exceptional == 6
    print("24 claws and 24 triangles correctly distinguished.")
    print("Both bases present in all six mixed claws with disjoint activity.")
