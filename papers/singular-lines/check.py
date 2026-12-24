"""Small certificates for the surface calculation and the line calculation.

Run with Python 3.10 or later. No third-party modules are used.

>>> identities()
True
>>> graded()[1]
(2, 3, 2, 2, 3)
>>> obstruction()
(11, 6, 18)
>>> obstruction(11)
(12, 6, 19)
>>> sections()
(6, 2)
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import isqrt, prod


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


@dataclass(frozen=True)
class Integer:
    """a + b omega, where omega^2 + omega + 1 = 0."""

    a: int
    b: int = 0

    def __add__(self, other):
        if isinstance(other, int):
            other = Integer(other)
        return Integer(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Integer(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            other = Integer(other)
        a, b, c, d = self.a, self.b, other.a, other.b
        return Integer(a*c - b*d, a*d + b*c - b*d)

    __rmul__ = __mul__

    def __pow__(self, n):
        return prod([self]*n, start=Integer(1))


def numerators(w, e):
    """Denominator 7H and numerators 49P and 343N of page 12."""
    h = 7*w + 4 + 12*e
    p = -336 - 224*e - (252 + 364*e)*w + (3 - 5*e)*w**2
    n = (64 - 1152*e + (8256 - 432*e)*w + (1956 + 1836*e)*w**2
         + (1 - 18*e)*w**3)
    dp = -252 - 364*e + 2*(3 - 5*e)*w
    return h, p, n, dp


def identities():
    """All cleared polynomials in w have degree at most seven."""
    e = Integer(0, 1)
    for w in range(8):
        h, p, n, dp = numerators(w, e)
        require((w+1)*n**2 == w*p**3 + h**6)
        require((p+3*w*dp)*h - 42*w*p == (3+e)*n)
        # 6 delta g = 7X - (8+5 omega) X_2, after cancelling X.
        require(6*(7*(7*w+4)*h - 294*w*(w+1)) == 7*h**2 - (8+5*e)*p)
    return True


PRIME = 1009
OMEGA = 374


def div(x, y):
    return x * pow(y, -1, PRIME) % PRIME


def rank(rows):
    """Row reduction over the chosen prime field."""
    pivots = {}
    for row in rows:
        v = [x % PRIME for x in row]
        for j, entry in enumerate(v):
            if not entry:
                continue
            if j not in pivots:
                pivots[j] = [div(x, entry) for x in v]
                break
            for i in range(j, len(v)):
                v[i] = (v[i] - entry*pivots[j][i]) % PRIME
    return len(pivots)


@lru_cache(None)
def points():
    """First 64 eligible x in increasing order and least positive y."""
    p, e = PRIME, OMEGA
    require(all(p % d for d in range(2, isqrt(p)+1)))
    require((e*e+e+1) % p == 0)
    roots = {}
    for y in range(1, p):
        roots.setdefault(y*y % p, y)
    result = []
    for x in range(1, p):
        w = x**3 % p
        y = roots.get((w+1) % p)
        h, a, b, _ = numerators(w, e)
        if not y or (h*a*b) % p == 0:
            continue
        u, v = div(x*a, h**2), div(y*b, h**3)
        require((v*v-u**3-1) % p == 0)
        result.append((x, y, u, v))
        if len(result) == 64:
            return tuple(result)
    raise ArithmeticError("too few points")


def monomials(k):
    return [t for t in product(range(k//2+1), repeat=4)
            if 2*(t[0]+t[2])+3*(t[1]+t[3]) == k]


def value(t, z):
    return prod(pow(a, b, PRIME) for a, b in zip(z, t)) % PRIME


def restrictions(k):
    return [[value(t, z) for z in points()] for t in monomials(k)]


def basis(k):
    a, b = 2*k % 3, k % 2
    return [(a+3*j, b, k) for j in range((7*k-2*a-3*b)//6+1)]


def primitive(t, point):
    """Function in (5) and derivative by the logarithmic derivative rule."""
    x, y, _, _ = point
    a, b, k = t
    h = div(7*x**3+4+12*OMEGA, 7)
    g = div(x**a * y**b, h**k)
    dlog = div(2*a*y, x) + div(3*b*x*x, y) - div(6*k*x*x*y, h)
    return g, g*dlog % PRIME


def graded():
    result = []
    for k in range(1, 6):
        rows = restrictions(k+1)
        extra = [[primitive(t, z)[1] for z in points()] for t in basis(k)]
        result.append((k, len(extra), rank(restrictions(k)),
                       rank(rows), rank(rows + extra)))
    return result


def velocity(z):
    _, _, u, v = z
    g, dg = primitive((2, 1, 1), z)
    du = div(v*g - div(u*dg, 3+OMEGA), 3)
    dv = div(u*u*g - div(v*dg, 3+OMEGA), 2)
    require((3*v*du - 2*u*dv - g) % PRIME == 0)
    require(((3+OMEGA)*(3*u*u*du - 2*v*dv) - dg) % PRIME == 0)
    return du, dv


def obstruction(weight=10):
    """Rows are images of the basis vectors, transposing (6)."""
    a, lower = restrictions(weight), restrictions(weight-4)
    block = []
    for t, row in zip(monomials(weight), a):
        derivative = []
        for val, z in zip(row, points()):
            du, dv = velocity(z)
            derivative.append(val*(div(t[2]*du, z[2]) + div(t[3]*dv, z[3])))
        block.append(row + derivative)
    block.extend([0]*len(points()) + row for row in lower)
    return rank(a), rank(lower), rank(block)


def sections():
    """Homogeneous equations for A, after a and V vanish, on page 22."""
    # 2 sigma^3 b - sigma^4 e modulo 1 - sigma^3
    d = [(2, 3+i) for i in range(2)] + [(-1, 4+i) for i in range(3)]
    first = [[a*int(k == j % 3) for k in range(3)] for a, j in d]
    # The three cubics in coordinates x+z,z,u
    last = [[a*int(k == j+i) for k in range(3, 10)]
            for a, j in [(1, 6), (2, 3), (-3, 4)] for i in range(4)]
    require((rank(first), rank(last)) == (3, 7))
    h0 = 5-rank(first) + 12-1-rank(last)
    return h0, h0-4


def bott():
    """Count inversions after the exterior-power decomposition."""
    pairs = [(5, 4), (5, 1), (4, -1), (2, 1), (2, -2), (-1, -2)]
    result = []
    for pair in pairs:
        w = pair + (3, 2, 0)
        result.append(None if len(set(w)) < 5 else sum(
            x < y for j, x in enumerate(w) for y in w[j+1:]))
    return result


def puncture():
    """Compare restrictions with the kernel of the cusp test."""
    def h(k):
        return len(basis(k))-1

    dims = [rank(restrictions(k)) for k in range(1, 11)]
    require(dims == [0, 2, 2, 3, 4, 6, 6, 9, 10, 11])
    # Formula (5) gives h(k+6)=h(k)+7, so one period suffices.
    for k in range(11, 17):
        require(h(k) == h(k-2)+h(k-3)-h(k-5))
    return [h(k)-d for k, d in enumerate(dims, 1)]


def main():
    require(identities())
    print("Three polynomial identities over Z[omega] verified at eight values.")
    print("Prime", PRIME, "omega", OMEGA, "evaluation points", len(points()))
    table = graded()
    require(table == [(1, 1, 0, 2, 2), (2, 3, 2, 2, 3), (3, 4, 2, 3, 5),
                      (4, 5, 3, 4, 6), (5, 6, 4, 6, 8)])
    print("k  R_k  B_k  B_(k+1)  combined")
    for row in table:
        print("%d %4d %4d %8d %9d" % row)
    require(len(basis(10)) == 12 and obstruction() == (11, 6, 18))
    print("Weight 10, weight 6, block", obstruction())
    require(len(basis(11)) == 13 and obstruction(11) == (12, 6, 19))
    print("Weight 11, weight 7, block", obstruction(11))
    require(puncture() == [0, 0, 1, 1, 1, 1, 1, 0, 0, 0])
    print("Puncture quotient in weights 1 to 10", puncture())
    require(sections() == (6, 2))
    print("Generator map h0, h1", sections())
    require(bott() == [0, 2, 3, None, None, 6])
    print("Cohomology degrees in the six summands", bott())


if __name__ == "__main__":
    main()
