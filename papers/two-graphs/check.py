"""Exact checks for the two graphs and the three trace coefficients.

>>> consecutive(2)
(3, 2, (2, 0, -2, 1, -1))
>>> bound(5, 2)
6
>>> bound(4, 1)
2
>>> branches(2, 1)
((1, -3, 2), (7, 3, 1))
"""

from fractions import Fraction as Q
from itertools import permutations, product


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def combine(a, b, x=1, y=1):
    return [[x*u+y*v for u, v in zip(left, right)] for left, right in zip(a, b)]


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def diagonal(entries):
    return [[x if i == j else 0 for j in range(len(entries))]
            for i, x in enumerate(entries)]


def consecutive(d):
    """Coefficients of x and y on Sym^d followed by Sym^(d-1)."""
    require(d >= 1)
    a, b = d+1, d
    r = a+b
    x = [[0]*r for _ in range(r)]
    y = [[0]*r for _ in range(r)]
    # In each block order the monomials by increasing exponent of V.
    for i in range(d):
        x[i][a+i] = 1            # multiply by U
        y[i+1][a+i] = 1          # multiply by V
        x[a+i][i+1] = i+1        # differentiate in V
        y[a+i][i] = d-i          # differentiate in U
    xy, yx = multiply(x, y), multiply(y, x)
    require(combine(xy, yx) == diagonal([b]*a + [a]*b))
    xx, yy = multiply(x, x), multiply(y, y)
    comm = combine(multiply(xx, yy), multiply(yy, xx), 1, -1)
    sign = diagonal([1]*a + [-1]*b)
    require(comm == multiply(sign, combine(xy, yx, 1, -1)))
    weights = tuple(n-2*i for n in (d, d-1) for i in range(n+1))
    require(comm == diagonal(weights) and comm[0][0] != 0)
    return a, b, weights


def bound(r, n):
    """Check the integer threshold after ramification and both losses."""
    require(r >= 3 and n >= 1)
    order = (r+1)*n//2
    e = 2*r
    initial = r-1
    changes = (r-1)*Q(e*n, 2)
    require(e*order-initial-changes <= e*n)
    require(e*(order+1)-initial-changes > e*n)
    require(e*(order+1)-initial > 2*e*n)
    return order


def weights(r, edges, cap):
    """An edge j to i means valuation v in row i and column j.

    >>> weights(3, {(0, 1): 1, (1, 2): 2, (2, 0): 2}, 3)
    (Fraction(5, 3), (Fraction(0, 1), Fraction(2, 3), Fraction(1, 3)))
    >>> weights(2, {(0, 1): 1, (1, 0): 4}, 2)
    (Fraction(2, 1), (Fraction(0, 1), Fraction(1, 1)))
    """
    h = min(edges.values())
    target = Q(cap)
    require(h <= target)
    for size in range(1, r+1):
        for path in permutations(range(r), size):
            if path[0] != min(path):
                continue
            cycle = list(zip(path, path[1:]+path[:1]))
            if all(edge in edges for edge in cycle):
                target = min(target, Q(sum(edges[edge] for edge in cycle), size))
    # Maximum length over paths of at most r-1 edges, with all starts allowed.
    delta = [Q(0)]*r
    for _ in range(r-1):
        prev = delta[:]
        for (j, i), v in edges.items():
            delta[i] = max(delta[i], prev[j]+target-v)
    moved = [v+delta[i]-delta[j] for (j, i), v in edges.items()]
    require(min(moved) >= target)
    require(target == cap or min(moved) == target)
    require(min(delta) >= 0 and max(delta) <= (r-1)*(target-h))
    return target, tuple(delta)


def branches(m, c):
    """Recover the three coefficients using multiplication by a cube root."""
    require(m > 0 and c >= 0)
    identity = diagonal([1, 1])
    t = [[0, -1], [1, -1]]
    powers = (identity, t, multiply(t, t))
    require(multiply(powers[2], t) == identity)
    s = combine(identity, t, 3, 1)
    adj = combine(identity, powers[2], 3, 1)
    require(multiply(s, adj) == diagonal([7, 7]))
    require(multiply(powers[2], s) == combine(identity, t, -2, -3))
    # Clear the common denominator in (adj/s - zeta^i)/(3*zeta^(2i))
    # and reverse all signs, which only changes the common factor.
    matrices = [multiply(combine(multiply(p, s), adj, 1, -1), p)
                for p in powers]
    mu = tuple(matrix[0][0] for matrix in matrices)
    require(mu == (1, -3, 2))
    for matrix, k in zip(matrices, mu):
        require(matrix == combine(matrices[0], identity, k, 0))
    ranks = 3*m+c, m+c, c
    require(sum(mu) == sum(x*y for x, y in zip(mu, ranks)) == 0)
    # h_i = h + shift_i q. Compare the coefficient of q^2.
    shift = (ranks[0]*mu[0], ranks[0]*mu[0] + ranks[1]*mu[1], 0)
    require(sum(mu[i]*(shift[i]+shift[i-1]) for i in range(3)) == -6*m)
    return mu, ranks


def precision(n, h):
    """Precision in the three-graph test, including the first excluded order.

    >>> precision(3, 1)
    (4, 5)
    """
    require(0 < 2*h <= n and 2*n < 7*h)
    order = 2*n-2*h
    p = order+1
    require(n < p <= min(5*h, n+3*h))
    require(p+2*h == 2*n+1 and p+n >= 2*n+1)
    return order, p


def main():
    for d in range(1, 21):
        consecutive(d)
    print("Consecutive pairs:", 20)
    print("Ranks and commutator diagonal:", consecutive(2))
    for r, n in product(range(3, 53), range(1, 101)):
        bound(r, n)
    print("Integer thresholds:", 50*100)
    print("Orders at ranks 4 and 5 for n = 1:", bound(4, 1), bound(5, 1))
    # Two vertices in each block. Zero denotes an absent edge.
    pairs = [(j, i) for j, i in product(range(4), repeat=2) if j//2 != i//2]
    count = 0
    for values in product((0, 1, 3), repeat=len(pairs)):
        edges = {p: v for p, v in zip(pairs, values) if v}
        if edges:
            weights(4, edges, Q(7, 2))
            count += 1
    print("Weighted bipartite graphs:", count)
    for m, c in product(range(1, 51), range(50)):
        branches(m, c)
    print("Three trace coefficients:", branches(1, 0)[0])
    print("Multiplicity triples:", 50*50)
    pairs = [precision(n, h) for h in range(1, 101)
             for n in range(2*h, (7*h+1)//2)]
    print("Three-graph precision pairs:", len(pairs))


if __name__ == "__main__":
    main()
