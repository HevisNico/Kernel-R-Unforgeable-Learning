"""Exact calculations for How many nodes force the rest? Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def rank(rows):
    a = [list(map(Q, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        for i in range(r+1, len(a)):
            if a[i][j]:
                q = a[i][j] / a[r][j]
                a[i] = [x-q*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


off = [5*i+j for i in range(5) for j in range(5) if i != j]
diag = [6*i for i in range(5)]


def unpack(v):
    a = [0]*25
    for i, x in zip(off+diag[:4], v):
        a[i] = x
    a[24] = -sum(v[-4:])
    return a


def remove_trace(a):
    t = Q(sum(a[i] for i in diag), 5)
    return [a[i] for i in off] + [a[i]-t for i in diag[:4]]


def columns(f, dim):
    return [f([int(i == j) for i in range(dim)]) for j in range(dim)]


def complex_ranks(k):
    """Test the maps at diag(1,...,1,0,...,0).

    >>> complex_ranks(3)
    (0, 21, 21, 0)
    >>> complex_ranks(4)
    (1, 24, 24, 1)
    """
    b = [int(i < k) for i in range(5)]
    adj = [prod(b[:i]+b[i+1:]) for i in range(5)]

    def left(a):
        return [v*b[i//5] for i, v in enumerate(a)]

    def right(a):
        return [v*b[i % 5] for i, v in enumerate(a)]

    def d1(a):
        return [sum(adj[i]*a[6*i] for i in range(5))]

    def d2(a):
        return [x-y for x, y in zip(right(unpack(a[:24])), left(unpack(a[24:])))]

    def d3(a):
        return remove_trace(left(a))+remove_trace(right(a))

    def d4(a):
        return [a[0]*adj[i//5] if i in diag else 0 for i in range(25)]

    maps = (d1, d2, d3, d4)
    matrices = [columns(f, d) for f, d in zip(maps, (25, 48, 25, 1))]
    for f, g in zip(maps, matrices[1:]):
        require(all(not any(f(v)) for v in g))
    answer = tuple(rank(m) for m in matrices)
    require(answer == ((0, 21, 21, 0) if k == 3 else (1, 24, 24, 1)))
    return answer


def euler(n):
    return ((21*n*n-15*n+12)//2)**2


def counts(n, k):
    """The first term omits the constant cohomology correction to r.

    >>> counts(1, 3)
    (51336, 6408, 137844)
    """
    a = euler(5*n)-25*euler(n)
    b = euler(-5*n)-25*euler(-n)
    square = 4*22*7*k*k
    chi_f = 24*euler(0)+square
    nodes = 50*6*21**2*n**4+square
    require(a == 66150*n**4-15750*n**3+1800*n-864)
    require(a+b+chi_f+24*euler(0) == nodes)
    correction = 5*n*(10-4*10+4*5)*n**3*2646
    require(nodes+correction == square)
    return a, chi_f, nodes


def binomial(a, k):
    return prod(a-i for i in range(k))//factorial(k)


def cancel(step):
    """Finite differences through degree four, including negative powers.

    >>> cancel(13)
    (5, -10, 10, -5, 1)
    """
    weights = tuple((-1)**(j-1)*comb(5, j) for j in range(1, 6))
    for scale in (-5, -1, 0, 1, 5):
        for k in range(5):
            value = sum(w*binomial(scale*step*j, k)
                        for j, w in enumerate(weights, 1))
            require(value == int(k == 0))
    return weights


def intersection():
    """Verify the node-polynomial coefficients and the cyclic average.

    >>> intersection()
    (15, 9, 39, 5544)
    """
    # The formal coordinates are u^4, u^2 C, u D, C^2.
    require((10**2-5*10, 2*10-5*3, -5, 1) == (50, 5, -5, 1))
    # Equality of quadratic forms on the plane R0+R1+R2=0.
    for x, y in ((1, 0), (0, 1), (1, 1)):
        r = (x, y, -x-y)
        squares = sum((3*(3*r[i]+r[(i+1) % 3]))**2 for i in range(3))
        require(squares == 63*sum(a*a for a in r))
    # Work in the formal basis G^2, GK before taking degrees.
    for g, h in ((1, 0), (0, 1), (21, 15)):
        ell = Q(25, 6)*g-Q(20, 3)*(g-h)
        u, v = 2*h-g, 4*h-g
        require(ell/5-Q(g, 6) == Q(2*u, 3))
        require(ell/5+Q(g, 6) == Q(v, 3))
    transversals = 3*5
    total = 42*transversals+14*u*v
    require(total == 616*9 == 5544)
    return transversals, u, v, total


def interpolation():
    """Check all subsets in a small Vandermonde example.

    >>> interpolation()
    (56, 56, 5)
    """
    values = range(1, 9)
    rows = [[x**i for i in range(5)] for x in values]
    tests = []
    for size in (3, 5):
        cases = list(combinations(rows, size))
        require(all(rank([row[:size] for row in case]) == size for case in cases))
        tests.append(len(cases))
    for fixed in combinations(values, 3):
        others = [x for x in values if x not in fixed]
        factors = [prod(x-y for y in fixed) for x in others]
        require(all(factors))
        residual = [[a, a*x] for a, x in zip(factors, others)]
        require(all(rank(pair) == 2 for pair in combinations(residual, 2)))
    return (*tests, len(others))


if __name__ == "__main__":
    for k in (3, 4, 5):
        print("Fibre ranks at matrix rank", k, complex_ranks(k))
    for n in range(1, 64):
        for k in range(-10, 11):
            counts(n, k)
        cancel(n)
    print("Rank polynomial before correction, Euler characteristic, nodes", counts(1, 3))
    print("Twist cancellation weights", cancel(13))
    print("Transversals, two surface degrees, average", intersection())
    print("Interpolation tests and remaining coordinates", interpolation())
