"""Numerical checks for effective correspondences at Fermat.

>>> plucker()
(45, 46)
>>> mixed()
-2520
>>> riemann_roch()
(1290, 6525)
>>> lines()
(27, 9, -6)
>>> three_indices()
(1260, (-1680, 4770, 4770, -1680), (1680, 4200, 1680))
>>> single_edge()
(6, (-8, 7, -8), (Fraction(40, 3), Fraction(40, 3)))
>>> convolve(three_indices(), 4, 11)
(3780, (-5040, 14310, 41220, 14310, -5040), (46620, 27270, 360, 27270, 46620))
>>> convolve(single_edge(), 5, 3)
(18, (-24, 37, 53, 53, 37, -24), (78, 17, 1, 1, 17, 78))
>>> scroll()
(-1, -21)
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def multiply(left, right):
    """Multiply homogeneous binary forms ordered by the first exponent."""
    out = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i+j] += a*b
    return tuple(out)


def plucker():
    """Integrate g^2 c_4(Sym^3 S*) on Gr(2,5) by the alternating coefficient."""
    weights = [(3-i, i) for i in range(4)]
    poly = (1,)
    for factor in weights + [(1, 1), (1, 1), (-1, 1)]:
        poly = multiply(poly, factor)
    square = poly[4]
    canonical = sum(i for i, _ in weights)-5
    twice_genus = 2+(1+canonical)*square
    require((square, canonical, twice_genus) == (45, 1, 92))
    return square, twice_genus//2


def mixed():
    """Pair the mixed tensor on five symplectic pairs, with the odd sign."""
    # The matrix of multiplication by 3+zeta in the basis (1,zeta).
    action = ((3, -1), (1, 2))
    form = ((0, 1), (-1, 0))
    coeff = [[6*sum(form[i][u]*action[u][j] for u in range(2))
              for j in range(2)] for i in range(2)]
    one = -sum(coeff[i][j]*coeff[k][l]*form[i][k]*form[j][l]
               for i, j, k, l in product(range(2), repeat=4))
    require(one == -2*6**2*7)
    return 5*one


def riemann_roch():
    """Compute the degrees and Euler characteristic on a product of curves."""
    square, genus = plucker()
    degree = 35*4*(square//3)-18*square
    self_intersection = 2*degree**2+35**2*mixed()
    canonical = 2*degree*(2*genus-2)
    chi = Q(self_intersection-canonical, 2)+(1-genus)**2
    require(degree > 2*genus-2)
    require(chi == (degree-genus+1)**2+Q(35**2*mixed(), 2) == 6525)
    return degree, int(chi)


def lines():
    """Use the pullback of a line and six exceptional classes on the plane blow-up."""
    basis = range(7)
    h = (3, -1, -1, -1, -1, -1, -1)
    sign = (1, -1, -1, -1, -1, -1, -1)
    points = range(1, 7)
    classes = [tuple(int(i == j) for i in basis) for j in points]
    for size, degree in ((2, 1), (5, 2)):
        classes.extend((degree,)+tuple(-int(i in chosen) for i in points)
                       for chosen in combinations(points, size))

    def pair(a, b):
        return sum(a[i]*b[i]*sign[i] for i in basis)

    require(len(set(classes)) == 27 and pair(h, h) == 3)
    require(all(pair(v, h) == 1 and pair(v, v) == -1 for v in classes))
    require(all(sum(v[i] for v in classes) == 9*h[i] for i in basis))
    for i, j in product(basis, repeat=2):
        matrix = sum(v[i]*v[j] for v in classes)
        diagonal = sign[i]*int(i == j)
        primitive = diagonal-Q(h[i]*h[j], 3)
        require(matrix == 3*h[i]*h[j]-6*primitive)
    return len(classes), 9, -6


def three_indices():
    """Ambient coefficients in the threefold and surface terms."""
    square, _ = plucker()
    degree, _ = riemann_roch()
    lines()
    polar = multiply(multiply((2, 1), (1, 2)), (1, 1))
    diagonal = 3*polar[0]
    correction = tuple(3*x*x-2*diagonal*x for x in polar)
    require(correction == (-12, 63, 63, -12))
    multiple = 35*diagonal**2
    penalty = 18*(square//3)**2
    three = tuple(35*4*x-(penalty if i in (1, 2) else 0)
                  for i, x in enumerate(correction))
    require(three == (-1680, 4770, 4770, -1680))
    require(3*4*multiple+9*three[0] == 0)
    require(3*4*multiple+9*three[1] == square*degree)
    require(multiple % 6 == 0)
    outer = 4*multiple//3
    surface = (outer, outer+4*multiple//2, outer)
    return multiple, three, surface


def single_edge():
    """The two elliptic degrees, the square and the surface correction."""
    lines()
    norm = 3**2-3+1
    a, b, weight = 29, 11, 3
    degrees = a-weight*norm, b-weight
    square = 2*(a*b-weight*(a+norm*b))
    beta = Q(degrees[0], 3)
    require(degrees == (8, 8) and beta == Q(8, 3))
    require(square == 2*(degrees[0]*degrees[1]-weight**2*norm) == 2)
    # The primitive action is unchanged after subtracting three norm sums.
    weights = tuple(x-3 for x in (3, 1, 0))
    require(weights == (0, -2, -3))
    multiple = 6
    outer = -multiple*4//3
    surface = (outer, outer-3*sum(weights), outer)
    elliptic = (Q(multiple, 3)*(4+beta),)*2
    return multiple, surface, elliptic


def convolve(blocks, dimension, copies):
    """Use the common direction of y, then the cubic in that direction."""
    multiple, first, second = blocks
    count = dimension+2-len(first)
    require(dimension in (4, 5) and len(first) == len(second)+1)
    a = multiply(first, (1,)*count)
    b = multiply(second, (0,)+(1,)*(count-1)+(0,))
    require(len(a) == len(b) == dimension+1)
    excess = tuple(3*(x+y) for x, y in zip(a, b))
    require(all(int(x) == x for x in excess))
    excess = tuple(map(int, excess))
    total = 3*multiple
    fill = tuple(copies*total-x for x in excess)
    require(min(fill) == {3780: 360, 18: 1}[total])
    require(all(x+y == copies*total for x, y in zip(excess, fill)))
    return total, excess, fill


def scroll():
    """Compare a smooth rational threefold scroll with the weighted planes."""
    degree = 7
    # F^2=0, H^2 F=1, H^3=degree on the scroll over the projective line.
    # c(T)=(1+2F)((1+H)^3-degree*F*(1+H)^2).
    tangent = [(comb(3, i), (2*comb(3, i-1)-degree*comb(2, i-1))
                if i else 0) for i in range(4)]
    # c(T_U)=(1+H)^8/(1+3H). Divide by c(T) through degree three.
    normal = []
    for i in range(4):
        h = sum(comb(8, i-j)*(-3)**j for j in range(i+1))
        f = 0
        for j in range(1, i+1):
            a, b = tangent[j]
            u, v = normal[i-j]
            h -= a*u
            f -= a*v+b*u
        normal.append((h, f))
    self_intersection = normal[3][0]*degree+normal[3][1]
    plane = sum(comb(4, 3-j)*(-3)**j for j in range(4))
    meeting = (1-plane)//2
    weights = (4, 2, 1)
    target = sum(a*b*(plane if i == j else meeting)
                 for i, a in enumerate(weights) for j, b in enumerate(weights))
    require((plane, meeting, self_intersection, target) == (-5, 3, -1, -21))
    return self_intersection, target


def main():
    print("Plucker square and genus", plucker())
    print("Mixed square", mixed())
    print("Fibre degree and Euler characteristic", riemann_roch())
    print("Lines, sum coefficient and primitive coefficient", lines())
    for name, blocks, copies in (("Three indices", three_indices(), 11),
                                 ("One edge", single_edge(), 3)):
        print(name, "blocks", blocks)
        for dimension in (4, 5):
            multiple, excess, fill = convolve(blocks, dimension, copies)
            print("Dimension", dimension, "multiple", multiple)
            print("Ambient coefficients", excess)
            print("Added coefficients", fill)
    print("Scroll and weighted planes", scroll())


if __name__ == "__main__":
    main()
