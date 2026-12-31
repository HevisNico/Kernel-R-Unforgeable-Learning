"""Exact checks for the two kernels.

>>> lattice()
(5, 4, 14, 6, 42)
>>> ranks()
(6, 5, 8, 10)
>>> mixed()
Fraction(2, 7)
>>> cokernel(8)
9
"""

from fractions import Fraction as Q
from math import comb, prod


def require(test):
    if not test:
        raise ArithmeticError("identity failed")


def add(x, y):
    return tuple(i + j for i, j in zip(x, y))


def scale(a, x):
    return tuple(a * i for i in x)


def dot(x, y):
    i, j = x
    a, b = y
    return i*(2*a + b) + j*(a + 2*b)


def rotate(x):
    i, j = x
    return -j, i+j


def phi(x):
    return add(scale(2, x), rotate(x))


def lattice():
    v, p = (1, 0), (0, 1)
    w, h, k = (2, 1), (-1, 2), (-4, 5)
    require(phi(v) == w and phi(h) == k)
    require(dot(v, h) == dot(w, k) == 0)
    for x in (v, p):
        for y in (v, p):
            require(dot(phi(x), phi(y)) == 7*dot(x, y))
    # Coefficients in 3 times the second column, then 6 times the fourth.
    require(rotate((-1, -1)) == (1, -2))
    require(rotate((-1, 1)) == (-1, 0))
    require(rotate((2, 0)) == (0, 2))
    for x, u in ((v, (-1, -1)), (p, (1, -2))):
        require(dot(x, add(scale(2, u), scale(3, x))) == 0)
    return dot(v, w), dot(p, w), dot(w, w), dot(h, h), dot(k, k)


def ranks():
    a, b, d, _, _ = lattice()
    require(2*a + b == d)
    c = (1, 1)
    u = (2, 0)
    r, s = dot(c, c)+2, dot(u, u)+2
    require(20-r == 2*(a+1) and 20-s == 2*(b+1))
    return a+1, b+1, r, s


def mixed():
    # Normalise the coefficient of s^7 to one. In (s-t)^6 times s
    # or t, all terms containing t^3 vanish.
    x = Q(1, comb(6, 1)-Q(comb(6, 2), comb(6, 1)))
    y = x / comb(6, 1)
    require(1-6*x+15*y == x-6*y == 0)
    return x


def contraction(n=22):
    # Compute the sixth Laplacian on y_1 (sum y_i^2)^6, at e_1.
    # Group multi-indices by a generating series in derivative pairs.
    def fact(j):
        return prod(range(1, j+1))

    values = [Q(fact(2*k+1), fact(k)**2) for k in range(7)]
    for _ in range(n-1):
        values = [sum(comb(2*k, k)*values[i-k] for k in range(i+1))
                  for i in range(7)]
    result = fact(6)**2 * values[6]
    require(result == prod(2*j*(n+2*j) for j in range(1, 7)))
    return int(result)


def cokernel(order):
    """Last Koszul map for x_i - i*t, through the given order.

    Work modulo all monomials of total degree > order. In each degree
    the five relations identify a monomial containing x_i with i times
    its neighbour obtained by replacing one x_i with t. Orient by the
    first positive exponent. Verify every edge, including the others.
    """
    from itertools import combinations_with_replacement
    dimension = 0
    for degree in range(order+1):
        words = list(combinations_with_replacement(range(6), degree))
        reduced = {degree*(0,): 1}
        for word in words[1:]:
            power = next(i for i, x in enumerate(word) if x)
            neighbour = (0,) + word[:power] + word[power+1:]
            reduced[word] = word[power]*reduced[neighbour]
            for i in range(power, degree):
                other = (0,) + word[:i] + word[i+1:]
                require(reduced[word] == word[i]*reduced[other])
        # Every nonconstant word in the x_i has a different pivot.
        require(len(reduced) == comb(5+degree, 5))
        dimension += len(words) - (len(reduced)-1)
    return dimension


def main():
    print("Pairings and polarisation squares", lattice())
    print("Expected codimensions and form rank bounds", ranks())
    print("Mixed coefficient", mixed())
    print("Six contractions in dimension 22", contraction())
    print("Last cokernel dimensions", tuple(cokernel(i) for i in range(9)))


if __name__ == "__main__":
    main()
