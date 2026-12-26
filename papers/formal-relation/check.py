"""Finite checks for the relation and the support obstructions.

>>> projector()
(7, 2)
>>> incidence()
(20, -14, 147, 22176)
>>> mixed(1, 4)
(2016, 2016, 84525, 22176)
>>> branches()
(3, 9)
>>> curve_bound(3402)[:2]
(4915, 378)
"""

from itertools import product
from math import comb, isqrt

import sympy as sp

I = sp.eye(2)
T = sp.Matrix([[0, -1], [1, -1]])
S = 3*I+T


def require(test):
    if not test:
        raise ArithmeticError("check failed")


def projector():
    """Graph transpose inverts the order-three matrix."""
    gram = sp.Matrix([[2, -1], [-1, 2]])
    adj = gram.inv()*S.T*gram
    require(T**3 == I and I+T+T**2 == sp.zeros(2))
    require(adj == 3*I+T**2 and adj*S == S*adj == 7*I)
    require(adj*S == 10*I+3*T+3*T**2)
    p = (7*I).row_join(S).col_join(adj.row_join(I))/8
    require(p*p == p and p.rank() == 2)
    require(p*S.col_join(I) == S.col_join(I))
    return S.det(), p.rank()


def incidence():
    """Coefficients of a point on one factor times G on the other."""
    g2, kg, l = 21, 15, 15
    a = sp.Rational(l, 3)
    h_i = a+sp.Rational(g2, 3)
    ch3 = 4*(a-h_i)/2
    require((4*a, h_i, ch3) == (20, 12, -14))
    k = sp.Symbol("k", integer=True)
    for delta in (-1, 0, 1):
        m = 3*k+delta
        correction = sp.cancel((4*m-delta)/3)
        require(correction == 4*k+delta)
        cross = sp.expand(4*m/3-correction)
        third = sp.expand(m*ch3-correction*g2/2+28*m-delta)
        require(cross == sp.Rational(delta, 3))
        require(third == sp.Rational(5*delta, 2))
        require(cross*g2**2 == 147*delta)
        require(2*g2*third-cross*kg*g2 == 0)
    require(4*22*7 == 616)
    return 4*a, ch3, g2**2//3, 9*22*7*4**2


def hilbert():
    n, u, delta = sp.symbols("n u delta")

    def base(x):
        return ((21*x*x-15*x)/2+6)**2

    v = u-n*(n-1)
    f = sp.Poly(base(u)-n*base(v)+(n-1)*base(u-n*n)-147*delta*v*v, u)
    require(f.degree() == 2)
    d = n**3*(n-1)/2
    degree = 6*21**2*d-2*147*delta
    require(sp.expand(f.nth(2)*2-degree) == 0)
    for index, residue, twist in product(range(4, 9), (-1, 0, 1), range(-3, 7)):
        require(f.as_expr().subs({n: index, delta: residue, u: twist}).is_integer)
    return sp.factor(f.nth(2))


def mixed(k, n):
    """Two projection degrees, mixed degree and incidence pairing."""
    delta = (k+1) % 3-1
    d = comb(n, 2)*n*n
    b = 2*21**2*d-147*delta
    require((b-6*delta) % 9 == 0)
    return 21*d, 21*d, b, 9*22*7*(4*k)**2


def graphs():
    """Check all six symplectic multipliers and the two ratios."""
    entries, ratios = set(), set()
    for i, j in product(range(3), repeat=2):
        if i == j:
            continue
        r = 2*T**i-T**j
        d = T**j/2+r/7
        require(r.det() == 7)
        entries.add(tuple(r))
        ratio = r.inv()*d
        require(ratio == I/7+(2*I-T**(j-i)).inv()*T**(j-i)/2)
        require(ratio.trace()**2 != 4*ratio.det())
        ratios.add(tuple(ratio))
    require((len(entries), len(ratios)) == (6, 2))
    return len(entries), len(ratios)


def squares():
    """Scalar identities valid for central commuting coefficients."""
    w, z, r, h, l, g, s, c = sp.symbols("w z r h l g s c")
    bracket = (1-h)*w*w+(3*r*z-l)*w+3*r*r*z*z-g
    square = ((1-h)*w+(3*r*z-l)/2)**2-(1-h)*bracket
    target = (s*z+c*l)**2+(1-h)*g+(sp.Rational(1, 4)-c*c)*l*l
    diff = sp.expand((square-target).subs(c, -3*r/(4*s)))
    require(sp.expand(diff.subs(s**2, r**2*(3*h-sp.Rational(3, 4)))) == 0)
    require((I-T)**2 == -3*T)
    require((I-T)/2-T**2/2 == I and -(I-T)/2-T**2/2 == T)
    a, b, p, q = sp.symbols("a b p q")
    block = sp.Matrix([[a, p], [q, -a]])
    require(block**2 == (a*a+p*q)*I)
    return True


def polarisation():
    """Check the cubic substitution and the second shift in Theorem 7."""
    x = sp.symbols("x:3")
    c = sp.symbols("c:3")
    w, a = sp.symbols("w a")

    def f(v):
        return v[0]**3+v[1]**3-2*v[2]**3+3*v[0]*v[1]*v[2]+v[1]*v[2]**2

    g = sum(b*sp.diff(f(x), y) for y, b in zip(x, c))
    l = sum(y*sp.diff(f(c), b) for y, b in zip(x, c))
    y = [u+w*v for u, v in zip(x, c)]
    require(sp.expand(f(y)-f(x)-w*g-w*w*l-w**3*f(c)) == 0)
    moved = g.xreplace(dict(zip(x, y)))
    require(sp.expand(moved.subs(w, a*l)-g-(2*a+3*a*a*f(c))*l*l) == 0)
    return True


def branches():
    """The normal ratio is (2-zeta)/(2-zeta squared)."""
    ratio = (2*I-T)*(2*I-T**2).inv()
    require(ratio == (3*I+T**2)*S.inv())
    p = [(T**i-ratio)*(3*T**(2*i)).inv() for i in range(3)]
    require(all(x.det() != 0 for x in p))
    require(sum(p, sp.zeros(2)) == sp.zeros(2))
    require(3*p[0]+p[1] == sp.zeros(2))
    n = -p[1]*p[0].inv()
    require(n == 3*I and n**2 == 9*I)
    # Expand the difference of the two sides in the free algebra.
    a = sp.Symbol("a")
    x, y = sp.symbols("X Y", commutative=False)
    z = a*x+(1-a)*y
    expr = z**2-z+a*(1-a)*(x-y)**2
    require(sp.expand(expr).xreplace({x**2: x, y**2: y}).expand() == 0)
    return n[0, 0], (n**2)[0, 0]


def curve_bound(m):
    """Genus, Euler characteristic and regularity bounds from (17)-(20)."""
    v = 6*21**2
    g = 1+(6*15*21+3*v)//2
    chi = 2*v+1-g
    require((g, chi) == (4915, 378) and m >= chi)
    limit = isqrt(m//chi)
    ell = m//v+1
    steps = [ell+5]
    require(ell*v > m and 2*g-2-(steps[0]-1)*v < -m)

    def poly(t):
        return ((21*t*t-15*t)//2+6)**2

    def section(j, t):
        b = 4-j
        return sum((-1)**i*comb(b, i)*poly(t-i) for i in range(b+1))

    for t in range(-2, 8):
        require(section(1, t) == v*t+1-g)
        for j in (2, 3, 4):
            value = comb(t+3+j-1, j)
            require(sum(comb(i+j-2, j-1) for i in range(t+4)) == value)
    for j in (2, 3, 4):
        a = steps[-1]
        gap = v*comb(a+ell+j-2, j)-section(j, a-1)
        steps.append(a+limit*max(0, gap))
    return g, chi, steps, max(4, limit, steps[-1])


if __name__ == "__main__":
    print("Norm and rank on the two test blocks", projector())
    print("Pure, third, quadratic and incidence coefficients", incidence())
    print("Quadratic coefficient of the Hilbert polynomial", hilbert())
    print("k, degrees, mixed degree, incidence value at n = 4")
    for k in (-5, -2, 1, 4, 7):
        print(k, *mixed(k, 4))
    print("Distinct multipliers and ratios", graphs())
    print("Completed squares", squares())
    print("Cubic substitution and shift", polarisation())
    print("Ratios required by the two traces", branches())
    genus, chi, steps, bound = curve_bound(3402)
    print("Curve genus and twisted Euler characteristic", genus, chi)
    print("First three regularity bounds at M = 3402", steps[:3])
    print("Final test bound at M = 3402", bound)
