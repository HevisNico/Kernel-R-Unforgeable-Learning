"""Exact calculations for Can one jet keep the same bundle? Python 3.10+."""

from fractions import Fraction as Q
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def rank(rows):
    a = [list(map(Q, row)) for row in rows]
    if not a:
        return 0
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


def coeff(f, j):
    return f[j] if 0 <= j < len(f) else 0


def truncated(m, n):
    """Expand a polynomial matrix over Q[s]/(s^n)."""
    return [[coeff(f, i-j) for f in row for j in range(n)]
            for row in m for i in range(n)]


def increment(m, a):
    return rank(truncated(m, a+1))-rank(truncated(m, a))


def prefix():
    """F=(f,tf), f=x^2-t^4(1+t), x=t^2+t^3/2 through order three.

    >>> prefix()
    (1, 1, Fraction(-1, 8), 23)
    """
    x = [Q(0), Q(0), Q(1), Q(1, 2)]
    d = [[[2*c for c in x]], [[0]+[2*c for c in x]]]
    b = [[[0, -1], [1]]]
    a = 3
    require(increment(d, 1) == 0)
    require(increment(d, a)+increment(b, a) == 2)

    def error(n):
        return sum(coeff(x, j)*coeff(x, n-j) for j in range(n+1))-int(n in (4, 5))

    # Order six is the last column in (4). Then use delayed corrections.
    require(all(error(i) == 0 for i in range(6)))
    for n in range(6, 24):
        require(len(x) == n-2)
        x.append(-Q(error(n), 2))
        require(all(error(i) == 0 for i in range(n+1)))
    return increment(d, a), increment(b, a), x[4], n


def double():
    """x^2 before and after adjoining 2x at x=0.

    >>> double()
    (0, 1, 1)
    """
    d0 = [[[0]]]
    d1 = [[[0]], [[2]]]
    b1 = [[[1], [0]]]
    for a in range(8):
        require(increment(d0, a) == 0)
        require(increment(d1, a)+increment(b1, a) == 2)
    return increment(d0, 0), increment(d1, 0), increment(b1, 0)


def boolean(d):
    """Restriction to weights at least two in degree at most d-2.

    >>> boolean(4)
    (11, 11)
    """
    require(d >= 2)
    points = [v for v in range(2**d) if v.bit_count() >= 2]
    terms = [v for v in range(2**d) if v.bit_count() <= d-2]
    matrix = [[int(v & w == w) for w in terms] for v in points]
    r = rank(matrix)
    require(len(terms) == r == len(points))
    return len(terms), r


def mul(x, y):
    return tuple(sum(coeff(x, i)*coeff(y, j-i) for i in range(j+1))
                 for j in range(5))


def correction():
    """Check (6) on a basis of the graph error ideal modulo t_0^5.

    >>> correction()
    ((0, 0, 4, 0, 1), (0, 0, 1, -2, -3), (0, 0, 0, 3, 3), (0, 0, 0, 0, 1))
    """
    one = (1, 0, 0, 0, 0)
    dual = (0, -1, -1, -1, -1)
    require(mul((1, -1), (1, 1, 1, 1, 1)) == one)
    tf = (0, 3, -3, 1, 0)
    power = one
    result = []
    for i in range(1, 5):
        power = mul(power, dual)
        out = tuple(2*int(i == j)-power[j]-int(i == 1)*tf[j] for j in range(5))
        require(out[:2] == (0, 0))
        result.append(out)
    return tuple(result)


def final_rank():
    """Rank reduction, cohomology increase and the two discriminant actions.

    >>> final_rank()
    ((-3, 0, 0, 0, 0), 1390, (1, 2))
    """
    powers = {1: -4, 10: 7, 12: -7, 21: 4, 22: -3}
    poly = tuple(sum(m*comb(i, j) for i, m in powers.items()) for j in range(5))
    require(poly == (-3, 0, 0, 0, 0))
    signs = tuple(sign*(3+1) % 3 for sign in (1, -1))
    require(signs[0] != signs[1])
    return poly, 10*sum(m*m for m in powers.values()), signs


if __name__ == "__main__":
    print("Increment pair, first correction, last order", prefix())
    print("Double equation, then derivative and relation", double())
    for d in range(4, 8):
        print("Boolean dimension and rank at d =", d, boolean(d))
    print("Four corrected graph errors", correction())
    print("Rank polynomial, cohomology increase and signs", final_rank())
