"""Exact calculations for Can one bundle move on both branches? Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def tr(a):
    return tuple(zip(*a))


def add(a, b, t=1):
    return tuple(tuple(x+t*y for x, y in zip(row, col))
                 for row, col in zip(a, b))


def scale(a, t):
    return tuple(tuple(t*x for x in row) for row in a)


def blocks(a, b, c, d):
    return tuple(x+y for x, y in zip(a+c, b+d))


def branches():
    """Work over Q in the basis 1, zeta of each field coordinate.

    >>> branches()
    (10, 10, 20, 66)
    """
    top = [I for I in combinations(range(6), 3) if 5 not in I]
    other = [I for I in combinations(range(6), 3) if 5 in I]
    i = ((1, 0), (0, 1))
    o = scale(i, 0)
    identity = blocks(i, o, o, i)
    zero = scale(identity, 0)
    t = ((0, -1), (1, -1))
    c = ((1, -1), (0, -1))
    b = ((2, -1), (-1, 2))
    deck = blocks(t, o, o, t)
    conj = blocks(c, o, o, c)
    require(add(add(mul(deck, deck), deck), identity) == zero)
    require(mul(conj, mul(deck, conj)) == mul(deck, deck))
    s = add(deck, identity, 3)
    sinv = scale(add(scale(identity, 2), deck, -1), Q(1, 7))
    require(mul(s, sinv) == identity)

    # Five pairs of K-lines with a sample positive diagonal form.
    # Include the opposite eigenspace in addition to the eleven graphs.
    parameters = [Q(n, 12) for n in range(-5, 6)]
    for a in range(1, 11, 2):
        d = a+1
        gram = blocks(scale(b, a), o, o, scale(b, d))
        j = blocks(o, scale(c, Q(1, a)), scale(c, Q(-1, d)), o)
        require(add(mul(tr(j), gram), mul(gram, j)) == zero)
        require(mul(j, deck) == mul(mul(deck, deck), j))
        require(mul(j, j) == scale(identity, Q(-1, a*d)))
        require(mul(tr(s), mul(gram, s)) == scale(gram, 7))

        def isometry(g):
            return mul(tr(g), mul(gram, g)) == gram

        require(isometry(conj))
        slopes = set()
        for u in parameters:
            h = u*u/(a*d)
            slope = 2*u/(1-h)
            slopes.add(slope)
            g = scale(add(scale(identity, 1-h), j, 2*u), 1/(1+h))
            inv = scale(add(scale(identity, 1-h), j, -2*u), 1/(1+h))
            require(mul(g, add(identity, j, -u)) == add(identity, j, u))
            require(g == scale(add(identity, j, slope), (1-h)/(1+h)))
            require(mul(g, inv) == identity and isometry(g))
            k = mul(s, mul(g, sinv))
            require(isometry(k) and mul(k, mul(s, inv)) == s)
        require(len(slopes) == len(parameters))
    return len(top), len(other), len(top)+len(other), comb(len(parameters)+1, 2)


def odd(l):
    """Coefficients of (3) and both Taylor tests.

    >>> odd(3)
    (Fraction(15, 8), Fraction(-5, 4), Fraction(3, 8))
    """
    out = [Q(0)]*l
    half = Q(1)
    for j in range(l):
        for i in range(j+1):
            out[i] += half*comb(j, i)*(-1)**(j-i)
        half *= Q(-1-2*j, 2+2*j)
    for x in (-1, 1):
        for k in range(l):
            value = sum(c*comb(2*i+1, k)*x**(2*i+1-k)
                        for i, c in enumerate(out) if 2*i+1 >= k)
            require(value == (x if k == 0 else 0))
    return tuple(out)


def rank_change():
    """Coefficients in x=1+t up to order four."""
    terms = {1: -4, 10: 7, 12: -7, 21: 4, 22: -3}
    return tuple(sum(c*comb(i, j) for i, c in terms.items()) for j in range(5))


def mixed(d):
    """Count by bidegree as well as by subtraction.

    >>> mixed(2)
    100
    """
    value = sum(comb(9+i, i)*comb(9+d-i, d-i) for i in range(1, d))
    require(value == comb(19+d, d)-2*comb(9+d, d))
    return value


if __name__ == "__main__":
    print("Cyclic, opposite, span, complementary pairs:", branches())
    for order in range(1, 21):
        odd(order)
    print("Odd polynomial at both signs, orders 1 through 20 passed")
    print("Coefficients for l = 3:", *(str(c) for c in odd(3)))
    require(rank_change() == (-3, 0, 0, 0, 0))
    print("Rank change through degree four:", rank_change())
    print("Mixed coefficients in degrees 2 through 6:", *(mixed(d) for d in range(2, 7)))
