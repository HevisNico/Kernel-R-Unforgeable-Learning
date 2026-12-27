"""Exact calculations for Can twenty dimensions suffice? Python 3.10+."""

from fractions import Fraction as Q
from itertools import product
from math import comb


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


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def local():
    """Conic restriction, pencil relations and tangent columns.

    >>> local()
    (3125, 25)
    """
    s = range(-2, 3)
    for a, b, u, v, h in product(s, repeat=5):
        x, y, z = a*a, a*b, b*b
        det = (x*z-y*y)*h+2*y*u*v-x*v*v-z*u*u
        require(det == -(a*v-b*u)**2)
    for a, b in product(s, repeat=2):
        grad = (b*b, -2*a*b, a*a)
        cols = [(2*a, b, 0), (0, a, 2*b)]
        require(all(dot(grad, c) == 0 for c in cols))
        require(rank(cols) == (2 if a or b else 0))
        require(dot((a*a, a*b, b*b), (-b, a, 0)) == 0)
        require(dot((a*a, a*b, b*b), (0, -b, a)) == 0)
    return len(s)**5, len(s)**2


def surface():
    """Dimensions from (3), the curve and (5), using the injection on page 7.

    >>> surface()
    ((55, 51), (16, 31), (24, 16))
    """
    def forms(j):
        return comb(j+3, 3) if j >= 0 else 0

    def eig(j):
        return (forms(j)-forms(j-5),
                2*forms(j-2)+forms(j-1)-2*forms(j-3)-forms(j-4))

    k2, points = 10, 16
    genus = 1+k2
    g, rem = divmod(2*genus+2-points, 4)
    require(g == 2 and rem == 0)
    a, pencil = k2//2, (k2//2-1)//2
    require((a, pencil) == (5, 2))
    require(forms(1) == a+1-g and forms(2)-1 == 2*a+1-g)
    require(4*a-points > 2*g-2 and 5*a-points > 2*g-2)
    require(3*a-pencil > 2*g-2)
    tangential = 3*a+pencil
    require(tangential-points == 1)
    lower = points+tangential+1-g-1
    require(eig(1) == (4, 1))
    w0 = (4*eig(1)[0]-1, 4*eig(1)[1])
    w1 = sum(eig(1))-4
    require(lower == 2*points-w1)
    jet = (points, lower)
    tangent = tuple(h-j-w for h, j, w in zip(eig(5), jet, w0))
    require(sum(tangent) == 10*(1+sum(eig(1)))-2*k2)
    return eig(5), jet, tangent


def periods():
    """Split model with ten coordinates of each deck type per period.

    >>> periods()
    (80, 52, 62, 28, 18)
    """
    even, odd = surface()[-1]
    n = 2*(even+odd)

    # Restrict scalars from Q(zeta) to Q, in the basis 1,zeta.
    def block(x, y):
        return ((x, -y), (y, x-y))

    def equation(i, j=None, factor=None):
        for k in range(2):
            row = [0]*(2*n)
            row[2*i+k] = 1
            if j is not None:
                row[2*j:2*j+2] = [-z for z in factor[k]]
            yield row

    one = block(1, 0)
    # Opposite eigenspace ratio (3+zeta^2)/(3+zeta) = (3-5*zeta)/7.
    ratio = block(Q(3, 7), Q(-5, 7))
    source, target = block(3, 1), block(2, -1)
    for i, j in product(range(2), repeat=2):
        require(sum(ratio[i][t]*source[t][j] for t in range(2)) == target[i][j])
    offset = even+odd
    normal = [r for i in range(n) if i % offset >= even for r in equation(i)]
    identity = [r for i in range(20) for r in equation(i, i+offset, one)]
    graph = [r for i in range(20)
             for r in equation(i, i+offset, one if i < 10 else ratio)]
    a, rem = divmod(rank(normal+graph), 2)
    require(rem == 0)
    b, rem = divmod(rank(normal+graph+identity), 2)
    require(rem == 0)
    require(a-20 > surface_pg()**2)
    return n, a, b, n-a, n-b


def surface_pg():
    return comb(4, 3)+1


def reduction():
    """Coefficients after substituting x = 1+t in the rank polynomial.

    >>> reduction()
    ((-3, 0, 0, 0, 0), 1390)
    """
    blocks = {1: -4, 10: 7, 12: -7, 21: 4, 22: -3}
    coeff = tuple(sum(m*comb(i, j) for i, m in blocks.items())
                  for j in range(5))
    require(coeff == (-3, 0, 0, 0, 0))
    increase = 2*surface_pg()*sum(m*m for m in blocks.values())
    require(8+sum(blocks.values()) == 5)
    return coeff, increase


def parity():
    """Offset twists for the two positive blocks on page 19.

    >>> parity()
    (16, 16, (0, 0, 0, 0, 0))
    """
    parts = [[], []]
    for bits in product(range(2), repeat=5):
        parts[sum(bits) % 2].append(1+sum(bit*2**i for i, bit in enumerate(bits)))
    even, odd = parts
    require(sorted(even+odd) == list(range(1, 33)))
    coeff = tuple(sum(comb(j, k) for j in even)-sum(comb(j, k) for j in odd)
                  for k in range(5))
    require(coeff == (0,)*5)
    return len(even), len(odd), coeff


if __name__ == "__main__":
    print("Conic samples and tangent samples", local())
    print("Sections, evaluation ranks and surface tangents", surface())
    print("Ambient dimension, two ranks and two nullities", periods())
    print("Rank coefficients and cohomology increase", reduction())
    print("Block sizes and difference coefficients", parity())
