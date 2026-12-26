"""Exact checks for the multiplier, the six graphs and the two counts.

>>> lattice()
(7, 14, 42, 10)
>>> signed()
(18, 1, -19, 7, -21, 14)
>>> len(rulings())
10
>>> degrees()
(143, 152)
"""

from itertools import product
from math import comb, factorial, gcd

import sympy as sp


def require(test):
    if not test:
        raise ArithmeticError("check failed")


def lattice():
    """Columns are coordinates on the distinguished lattice."""
    q = sp.Matrix([[2, -1], [-1, 2]])
    rot = sp.Matrix([[0, -1], [1, -1]])
    u = 3*sp.eye(2)+rot
    v, p, h = map(sp.Matrix, ([1, 0], [1, 1], [1, 2]))
    w, hp = u*v, u*h

    def pair(x, y):
        return (x.T*q*y)[0]

    require(rot**3 == sp.eye(2) and u.T*q*u == 7*q)
    require(w == 2*v+p and hp == sp.Matrix([1, 5]))
    require(pair(v, h) == pair(w, hp) == 0)
    require(pair(w, w) == 14 and pair(hp, hp) == 42)
    f2, p2 = -(v+p)/3, (v-2*p)/3
    c = pair(v, p2)-pair(f2, p)
    b2 = 2*f2+p2+c*v
    require(c == 1 and -pair(h, f2) == 1)
    require(-pair(hp, b2) == 10 and -pair(w, b2)/14 == sp.Rational(1, 7))
    return u.det(), pair(w, w), pair(hp, hp), -pair(hp, b2)


def volume():
    """Differentiate the two Fujiki polynomials before contraction."""
    t, a, b = sp.symbols("t a b")
    factors = []
    for n in (2, 8):
        f = sp.factorial2(2*n-1)*(a+2*t*b)**n/factorial(2*n)
        factors.append(f.expand().coeff(t, 1))
    require(sp.expand(factors[0]*factors[1]) ==
            sp.factorial2(3)*sp.factorial2(15)*a**8*b**2 /
            (factorial(3)*factorial(15)))
    require(4+16 == 20 and 3+15 == 18)
    return sp.factor(factors[0]*factors[1])


# Pairs represent a + b zeta with zeta^2 + zeta + 1 = 0.
def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(k, x):
    return k*x[0], k*x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def bar(x):
    return x[0]-x[1], -x[1]


def combine(weights, entries):
    out = (0, 0)
    for k, x in zip(weights, entries, strict=True):
        out = add(out, scale(k, x))
    return out


def equations():
    powers = [(1, 0), (0, 1), (-1, -1)]
    s = (2, -1)
    require(mul(s, bar(s)) == (7, 0))
    require(mul(s, mul(s, s)) == (1, -18))
    require(mul(bar(s), powers[1]) == (-1, 2))
    columns, first, second, action = [], [], [], []
    for step, i in product((1, -1), range(3)):
        x, y = powers[i], powers[(i+step) % 3]
        r = add(scale(2, x), scale(-1, y))
        require(mul(r, bar(r)) == (7, 0))
        require(mul(r, r) == add(scale(8, bar(x)), scale(5, bar(y))))
        require(mul(bar(r), y) == add(scale(2, powers[step]), (-1, 0)))
        sq = add(mul(r, r), scale(-1, mul(s, s)))
        columns.append([x[0]+2*x[1], y[0]+2*y[1], *sq, step])
        first.append(x)
        second.append(y)
        action.append(r)
    return sp.Matrix(columns).T, first, second, action


def signed():
    """Recover the primitive generator without prescribing the weights."""
    m, first, second, action = equations()
    require(m[:4, :].rank() == 4 and m.rank() == 5)
    v, = m.nullspace()
    c = [int(x*sp.ilcm(*(a.q for a in v))) for x in v]
    if c[1] < 0:
        c = [-x for x in c]
    require(gcd(*c) == 1 and sum(c[:3]) == sum(c[3:]) == 0)
    s = (2, -1)
    require(combine(c, first) == scale(15, s))
    require(combine(c, second) == scale(-24, s))
    require(combine(c, action) == scale(54, s))
    require(combine(c, [mul(x, x) for x in action]) == (0, 0))
    require(tuple(c) == (18, 1, -19, 7, -21, 14))
    return tuple(c)


def pencils():
    out = []
    for r in range(1, 5):
        for g in range(r+2):
            d = r+2-g
            dim = 4 if g <= 1 else 3 if g == 2 else 2
            bad = r if d == 1 else int(2*d-2 < 4)
            require(dim+g-bad <= 5)
            out.append(r-3+dim+9-d-bad+29-4)
    require(max(out) == 34)
    return max(out)


def rulings():
    """Columns t, a, v, d, e, bound in Lemma 11."""
    out = []
    for t, a, d in product((5, 6), range(6), range(1, 10)):
        j, e = t-3, 9-a-d
        v = 4 if a <= 1 else 5-a
        if 2*(d-1) < v or (j+1)*(e-j) < j*v:
            continue
        fixed = 8+(t-2)*(6-t)+min(4, v+1)+int(a == 1)-3
        bound = fixed+2*d+1-v+(j+1)*(e+1)-1-j*v+10-v
        out.append((t, a, v, d, e, bound))
    require([max(x[-1] for x in out if x[0] == t) for t in (5, 6)] == [33, 34])
    return out


def cubics():
    points = [min(9, 3*i+1) for i in range(4)]
    curve = [sum(points[:i+1]) for i in range(4)]
    ranks = comb(7, 3)-2, sum(curve)
    require(curve == [1, 5, 12, 21] and ranks == (33, 39))
    require(34-min(ranks) < 2)
    return ranks


def degrees():
    """Check all residues in the passage to the modulus nine."""
    for m, h in product(range(27), repeat=2):
        require(((33*m+75*h) % 27 == 0) == ((h-m) % 9 == 0))
    require(5*7+8*12 == 131)
    return 5*7+9*12, 5*28+12


def polynomial():
    n, u = sp.symbols("n u")

    def p(x):
        return ((21*x**2-15*x)/2+6)**2

    f = sp.Poly(p(u)-n*p(u-n*(n-1))+(n-1)*p(u-n**2), u)
    require(f.degree() == 2)
    degree = 6*21**2*n**2*n*(n-1)/2
    require(sp.expand(2*f.nth(2)-degree) == 0)
    require(4*22*7 == 616 and 9*22*7*4**2 == 22176)
    return tuple(sp.factor(f.nth(i)) for i in (2, 1, 0))


if __name__ == "__main__":
    print("Index on A2, squares of w and h', divisor pullback", lattice())
    print("Product derivative at equal quadratic and linear inputs", volume())
    print("Five rows for the six graphs")
    for row in equations()[0].tolist():
        print(*row)
    print("Primitive integral generator", signed())
    print("Primitive coefficient of the adjoint of S", 54)
    print("Pencil count at most", pencils())
    print("Two maps, t a v d e bound")
    for row in rulings():
        print(*row)
    print("Cubic ranks at least", cubics())
    print("Bounds for absolute rho one and at least two", degrees())
    print("Quadratic, linear and constant coefficients of P_n")
    for expression in polynomial():
        print(expression)
