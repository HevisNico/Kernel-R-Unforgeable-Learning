"""Exact checks for When do twenty periods force the rest? Python 3.10+."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod

from conditioning import grid_bound, limit_chart, small_grids


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def rank(rows):
    """Row rank over Q."""
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for j, c in enumerate(v):
            if not c:
                continue
            if j not in pivots:
                pivots[j] = [x / c for x in v]
                break
            for k in range(j, len(v)):
                v[k] -= c * pivots[j][k]
    return len(pivots)


def det(rows):
    """Bareiss elimination with row swaps over the integers.

    >>> det([[0, 3], [2, 1]])
    -6
    """
    a = [list(row) for row in rows]
    n = len(a)
    sign = previous = 1
    for j in range(n - 1):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return 0
        if p != j:
            a[j], a[p] = a[p], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                x = pivot * a[i][k] - a[i][j] * a[j][k]
                require(x % previous == 0)
                a[i][k] = x // previous
        previous = pivot
    return sign * a[-1][-1]


BASIS = tuple(product(range(4), repeat=2))


@cache
def monomial(i, j):
    """Reduce t^i w^j using w^4 = w and t^4 = -1 - w^2 + t w^2.

    >>> monomial(0, 4) == monomial(0, 1)
    True
    """
    if j >= 4:
        return monomial(i, j - 3)
    if i >= 4:
        terms = monomial(i - 4, j), monomial(i - 4, j + 2), monomial(i - 3, j + 2)
        return tuple(-a - b + c for a, b, c in zip(*terms))
    return tuple(int((i, j) == pair) for pair in BASIS)


def multiply(v, terms):
    """Multiply a coordinate vector by a sum of c*t^a*w^b terms."""
    out = [0] * len(BASIS)
    for (i, j), x in zip(BASIS, v):
        if x:
            for c, a, b in terms:
                for k, y in enumerate(monomial(i + a, j + b)):
                    out[k] += c * x * y
    return tuple(out)


def nodes():
    """Check both equations and multiply by the Jacobian on the full basis.

    >>> nodes()[:2]
    (16, 16)
    """
    basis = [monomial(i, j) for i, j in BASIS]
    f = [(1, 4, 0), (1, 0, 0), (1, 0, 2), (-1, 1, 2)]
    g = [(1, 0, 4), (-1, 0, 1)]
    require(all(not any(multiply(v, poly)) for v in basis for poly in (f, g)))
    ft = [(4, 3, 0), (-1, 0, 2)]
    gw = [(4, 0, 3), (-1, 0, 0)]
    jac = [multiply(multiply(v, ft), gw) for v in basis]
    result = rank(basis), rank(jac), det(jac)
    require(result == (16, 16, 16319393361186048))
    return result


def sections(d):
    """All t^i w^j obtained from degree d products of 1, t, t^2, w."""
    return [monomial(i, j) for j in range(d + 1) for i in range(2 * (d - j) + 1)]


def jets():
    """Ranks of the three section spaces and the two derivative images.

    >>> jets()[-2:]
    (15, 31)
    """
    v3, v4, v5 = map(sections, (3, 4, 5))
    tv = [multiply(v, [(1, 1, 0)]) for v in v3]
    wv = [multiply(v, [(1, 0, 2)]) for v in v3]
    zero = (0,) * len(BASIS)
    odd = [v + zero for v in v3] + [zero + v for v in v4]
    odd += [u + w for u, w in zip(tv, wv)]
    result = rank(v3), rank(v4), rank(v5), rank(v3 + tv), rank(odd)
    require(result == (14, 16, 16, 15, 31))
    return result


def vandermonde(indices):
    """Vandermonde divided by the product of the column factorials."""
    return Q(prod(y - x for x, y in combinations(indices, 2)),
             prod(factorial(k) for k in range(len(indices))))


def sample(rows, degrees, perturb=False):
    """Evaluate the minor of L U(n) and test its leading term by differences.

    The columns represent x^d, optionally with a lower term (-1)^d x^(d-1).

    >>> sample((0, 2), (1, 3), True)
    (3, 4)
    """
    r = len(rows)
    degree = sum(degrees) - r * (r - 1) // 2
    leading = vandermonde(rows) * vandermonde(degrees)
    require(leading.denominator == 1 and leading > 0)

    # Store coefficients of each L U(n) entry, low powers of n first.
    def entry(i, d):
        return [comb(i, d - j) * comb(d, j) for j in range(d + 1)]

    matrix = [[entry(i, d) for d in degrees] for i in rows]
    if perturb:
        for i, row in zip(rows, matrix):
            for d, coeffs in zip(degrees, row):
                if d:
                    for j, c in enumerate(entry(i, d - 1)):
                        coeffs[j] += (-1)**d * c

    def evaluate(coeffs, n):
        value = 0
        for c in reversed(coeffs):
            value = value * n + c
        return value

    values = [det([[evaluate(c, n) for c in row] for row in matrix])
              for n in range(degree + 2)]
    for _ in range(degree):
        values = [y - x for x, y in zip(values, values[1:])]
    require(values == [factorial(degree) * leading] * 2)
    return degree, int(leading)


def small_samples():
    """All nonempty square minors for b = 5, with and without lower terms."""
    count = 0
    for r in range(1, 6):
        choices = list(combinations(range(5), r))
        for rows, degrees, perturb in product(choices, choices, (False, True)):
            sample(rows, degrees, perturb)
            count += 1
    require(count == 502)
    return count


def bounds():
    """Count potential exceptional integers and check extrapolation at 36.

    >>> bounds()
    (5407834079340, -2911599583035391, 2911599583035391)
    """
    exceptions = sum(r * (37 - r) * comb(37, r) for r in (4, 20))
    newton = sum((-2)**j * comb(36, j) for j in range(20))
    weights = [prod(Q(36 - j, i - j) for j in range(20) if j != i)
               for i in range(20)]
    require(all(sum(w * i**k for i, w in enumerate(weights)) == 36**k
                for k in range(20)))
    require(18**19 < prod(range(17, 36)))
    norm = sum(map(abs, weights))
    require(exceptions == 5407834079340)
    require(newton == sum((-1)**i * w for i, w in enumerate(weights)))
    require(newton == -2911599583035391 and abs(newton) == norm)
    return exceptions, newton, int(norm)


if __name__ == "__main__":
    print("Basis rank, Jacobian rank and determinant", nodes())
    print("V3, V4, V5, V3 + t V3 and odd jet ranks", jets())
    print("Small finite-difference tests", small_samples())
    for indices in ((0, 12, 24, 36), tuple(range(19)) + (36,)):
        size = len(indices)
        result = sample(indices, range(37 - size, 37))
        require(result[0] == size * (37 - size))
        print("Degree and leading coefficient for b = 37, r =", size, result)
    print("Exceptional count bound, Newton value and Lagrange norm", bounds())

    print("Small-grid evaluations", small_grids())
    print("Maximum row sum on the 37-point grid", grid_bound())
    print("Limiting matrix entries checked", limit_chart())
