"""Audit (19) on exact two-dimensional examples and scan a finite filter.
The first check concerns the leading polynomial, the second is exact SGD.
Both optimize or compare second moments, not a finite Bayes error.
"""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from check import leading_term


def mean(data):
    return sum(data)/len(data)


def variance(data):
    return mean([x*x for x in data])-mean(data)**2


def residual(pairs, mask):
    pools = defaultdict(list)
    for groups, target in pairs:
        key = tuple(g if bit else tuple(sorted(g)) for bit, g in zip(mask, groups))
        pools[key].append(target)
    return sum(variance(pool)*len(pool) for pool in pools.values())/len(pairs)


def edges():
    # Project onto different test vectors at the two edges.
    rows = list(product(range(3), repeat=2))
    directions = [(Q(1, 2), Q(-3, 5)), (Q(2, 7), Q(4, 5))]
    def value(x, y, d):
        return sum(a*b for a, b in zip(d, leading_term(x, y, 1)))
    singles = []
    for d in directions:
        edge = [((a, b), value(a, b, d)) for a, b in product(rows, repeat=2)]
        costs = {m: residual(edge, m) for m in product(range(2), repeat=2)}
        left = costs[0, 0]-costs[1, 0]
        right = costs[0, 0]-costs[0, 1]
        both = costs[0, 0]-left-right
        assert min(left, right, both) > 0
        singles.append((left, right, both))
    two = [((a, b, c), value(a, b, directions[0])+value(b, c, directions[1]))
           for a, b, c in product(rows, repeat=3)]
    for mask in product(range(2), repeat=3):
        m = [1-x for x in mask]
        prediction = sum(m[i]*l+m[i+1]*r+max(m[i], m[i+1])*z
                         for i, (l, r, z) in enumerate(singles))
        assert residual(two, mask) == prediction
    print("Two adjacent edges, 729 streams, 8 schedules: exact residuals agree")


def scan(n, b=4):
    # q=(2,-1), H=diag(1,2), X=+/- (1,1). One name removed.
    # Same scalar step sequence for every horizon.
    h = lambda i: (16+i)**(-.55)
    matrix = [1., 1.]
    coefficients = []
    for i in range(n, 1, -1):
        frac = (b-1)/b if i == n else 1.
        old = [p*(1-frac*h(i)*j) for j, p in enumerate(matrix, 1)]
        diff = [u*h(i-1)-v*h(i) for u, v in zip(old, matrix)]
        coefficients.append(((2*diff[0]-diff[1])**2, (n-i)*h(n)))
        matrix = old
    # Slot energies omit a common positive constant.
    k = int(.5/h(n))
    selected = sorted(coefficients, reverse=True)[:k]
    times = [t for _, t in selected]
    ratio = sum(x for x, _ in selected)/sum(x for x, _ in coefficients[:k])
    print(f"n={n:6d} k={k:4d} peak={selected[0][1]:.5f} "
          f"range=[{min(times):.5f},{max(times):.5f}] gain={ratio:.4f}")
    return selected[0][1], ratio


if __name__ == "__main__":
    edges()
    for horizon in (1024, 8192, 65536):
        peak, gain = scan(horizon)
    assert .64 < peak < .74 and gain > 1.5
