"""Exact checks for the period coefficients on the cubic fivefold.

>>> traces(3, 1, 0)
((3, 1), (2, -1), (18, 36))
>>> traces(5, 3, 2) == traces(3, 1, 0)
True
>>> fermat()
(21, 21, 2)
>>> pole()
Fraction(1, 2)
>>> filtering(7)
(8, 2)
>>> third()
(Fraction(-4, 3), Fraction(1, 3), Fraction(-1, 2))
>>> example()
(0, 2)
"""

from fractions import Fraction as Q
from itertools import product
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def multiply(x, y):
    """Use pairs for the coefficients of 1 and zeta."""
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def traces(m0, m1, m2):
    """The two eigenvalues and the difference of their cubes."""
    s = m0-m2, m1-m2
    b = m0-m1, m2-m1
    require(b == (s[0]-s[1], -s[1]))
    norm = m0*m0+m1*m1+m2*m2-m0*m1-m1*m2-m2*m0
    require(multiply(s, b) == (norm, 0))
    require((norm == 0) == (m0 == m1 == m2))
    # The volume form contributes one extra power of zeta.
    roots = ((1, 0), (0, 1), (-1, -1))

    def action(z_degree):
        coeff = [roots[(z_degree+1)*j % 3] for j in range(3)]
        return tuple(m0*a+m1*c+m2*d for a, c, d in zip(*coeff))

    # w*x goes to z*w*x*d at first order.
    # z*w goes to w*d^2 at second order.
    require(action(0) == s and action(1) == b)
    d1, d2 = b, s
    require(multiply(action(0), d1) == multiply(action(1), d2))
    left = multiply(action(0), multiply(d2, d2))
    right = multiply(action(1), multiply(d1, d1))
    diff = left[0]-right[0], left[1]-right[1]
    v = (m0-m1)*(m0-m2)*(m1-m2)
    require(diff == (3*v, 6*v))
    require((diff == (0, 0)) == (len({m0, m1, m2}) < 3))
    return s, b, diff


def fermat():
    """Monomials are bit masks in x_0,...,x_4,z,w modulo their squares."""
    z, w = 1 << 5, 1 << 6
    base = [[u for u in range(32) if u.bit_count() == j] for j in range(6)]
    cover = [[u for u in range(128) if u.bit_count() == j] for j in range(8)]
    require([len(row) for row in base] == [comb(5, j) for j in range(6)])
    require([len(row) for row in cover] == [comb(7, j) for j in range(8)])

    def monomial(a, b):
        return None if a & b else a | b

    # Each quadric monomial is detected after multiplication by some x_i.
    for q in base[2]:
        require(monomial(z | w, z | q) is None)
        detected = [monomial(x | w, z | q) for x in base[1]]
        require(sum(y in cover[5] for y in detected) == 3)
    for u in base[3]:
        require(monomial(u, z | w) in cover[5])
    require(len({monomial(u, w) for u in base[4]}) == 5)
    # Square the sum x_0*x_1 + x_2*x_3, retaining both mixed terms.
    terms = (0b00011, 0b01100)
    square = [monomial(a, b) for a, b in product(terms, repeat=2)]
    require(square == [None, 0b01111, 0b01111, None])
    return len(cover[2]), len(cover[5]), square.count(0b01111)


def pole():
    """Use partial_z F = 3*z^2 and pole orders four and five."""
    # Differentiate the numerator remaining after removing z^2.
    first = -3*Q(2-2, 3*(4-1))
    second = comb(4, 2)*Q(3-2, 3*(5-1))
    require(first == 0 and second == Q(1, 2))
    return second


def filtering(r):
    """After t=u^e, entry (i,j) gains j-i in filtration order."""
    e = r+1
    orders = [e+j-i for i, j in product(range(r), repeat=2)]
    require(min(orders) == e-(r-1) > 0)
    require(all(j-i > 0 for i in range(r) for j in range(i+1, r)))
    return e, min(orders)


def third():
    """Reduce -10*z^4*B*d^3 at pole six and correct the graph coordinate."""
    fifth = -comb(5, 3)*Q(4-2, 3*(6-1))
    # d^2 = sum f_i A_i and partial_i W = -f_i.
    fourth = -fifth/(5-1)
    # The change of frame at order two is -div(B A)/6.
    frame = -pole()/(4-1)
    correction = -(-3)*frame
    require(fifth == -Q(4, 3) and fourth == Q(1, 3))
    require(frame == -Q(1, 6) and correction == -Q(1, 2))
    require(fourth+correction == -Q(1, 6))
    return fifth, fourth, correction


def example():
    """Fermat example d=x_0*(x_1+x_2+x_3), A_0=(x_1+x_2+x_3)^2/3."""
    # Keep repeated indices until after checking the polynomial identity.
    d = [(0, i) for i in range(1, 4)]
    terms = list(product(range(1, 4), repeat=2))
    square = [sorted(a+b) for a, b in product(d, repeat=2)]
    require(square == [sorted((0, 0)+u) for u in terms])
    reduced = [u for u in square if len(set(u)) == 4]
    require(not reduced)
    mixed = [sorted(a+b) for a, b in product(d, terms) if len(set(a+b)) == 4]
    require(mixed == [[0, 1, 2, 3]]*6)
    coefficient = Q(len(mixed), 3)
    require(coefficient == 2)
    return len(reduced), int(coefficient)


def main():
    for ranks in product(range(16), repeat=3):
        traces(*ranks)
    print("Multiplicity triples:", 16**3)
    print("Eigenvalues and cube difference at (3,1,0):", traces(3, 1, 0))
    print("Fermat dimensions and mixed coefficient:", fermat())
    print("Reduced second coefficient:", pole())
    for r in range(1, 101):
        filtering(r)
    print("Filtration ranks:", 100)
    print("Third coefficient, two reductions and frame correction:", *third())
    print("Fermat square and coefficient of x_0*x_1*x_2*x_3:", *example())


if __name__ == "__main__":
    main()
