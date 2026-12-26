#!/usr/bin/env python3
"""When does reality force triple contact?

Exact checks for pages 6-13. Python 3.10+ and SymPy (tested with 1.14).
The geometric comparison and the proof by real lines are in the paper.

>>> criterion(sp.Rational(7, 3), 6, 0)
(True, True)
>>> criterion(1, 1, 0)
(True, False)
>>> criterion(1, 29, 0)
(False, False)
"""
from itertools import permutations
import sympy as sp

p, q, c, t, Z, m = sp.symbols("p q c t Z m")
x, y, z, w, a, b, d, h = sp.symbols("x y z w a b d h")


def criterion(p, q, c):
    """Return (real, rational) for exact arguments in Q(i).

    Assume a smooth extension as on page 2. This function tests only the
    coefficients of the surface restriction. It cannot certify smoothness.
    """
    def exact(z):
        z = sp.sympify(z)
        if z.has(sp.Float):
            raise TypeError("Use exact numbers such as sp.Rational(7, 3).")
        return sp.QQ_I.to_sympy(sp.QQ_I.from_sympy(sp.expand_complex(z)))

    p, q, c = map(exact, (p, q, c))
    if c == 0 and sp.expand(4*p**3-q**2) == 0:
        raise ValueError("Singular surface for c = 0 and q^2 = 4p^3.")
    if c != 0 or p == 0:
        return False, False
    if q == 0:
        return True, True
    delta = exact(q**2/p**3)
    if not delta.is_Rational or not (0 < delta < 4):
        return False, False
    polynomial = sp.Poly(delta*t**3 - 3*t + 1, t, domain=sp.QQ)
    return True, len(polynomial.ground_roots()) == 3


def zero(expr):
    """Require zero in the fraction field."""
    value = sp.cancel(expr)
    if value != 0:
        raise ArithmeticError(value)


def chart():
    f = x**3 - 3*p*x*y**2 + q*y**3 + z**2*w + w**3 + c*y**2*z
    X, W = a*y + b*z, d*y + h*z
    Q = x**2 + x*X + X**2 - 3*p*y**2
    R = z**2 + w**2 + w*W + W**2
    restriction = f.subs({x: X, w: W})
    zero(f - ((x-X)*Q + (w-W)*R + restriction))
    det = sp.Matrix([x-X, Q, w-W, R]).jacobian([x, y, z, w]).det()
    value = -sp.Poly(det, x, y, z, w).coeff_monomial(x*z)/6
    zero(value - (a*(2+3*h**2) - 3*b*d*h)/2)
    equations = sp.Poly(restriction, y, z)
    coefs = [equations.coeff_monomial(y**(3-i)*z**i) for i in range(4)]
    zero(coefs[3] - (b**3+h+h**3))
    zero(coefs[2] - (3*a*b**2 + d*(1+3*h**2)))
    mat = sp.Matrix([[2+3*h**2, -3*b*h], [3*b**2, 1+3*h**2]])
    zero(mat.det() - 2 - 9*h*coefs[3])
    subs = {a: t*(1+3*h**2), d: -3*t*b**2}

    def reduce_b(val):
        return sp.rem(sp.expand(val.subs(subs)), coefs[3], b)

    zero(reduce_b(coefs[0]) - ((1-18*h**2-27*h**4)*t**3 - 3*p*t*(1+3*h**2)+q))
    zero(reduce_b(coefs[1]) - (3*b*(t**2*(1-3*h**2)-p) + c))
    zero(reduce_b(coefs[2]))
    zero(reduce_b(value)-t)
    print("Line chart, determinant and elimination checked.")


def initial_values():
    r, s = sp.symbols("r s")
    A = [r, s, -r-s]
    B = [1, -sp.Rational(1, 2), -sp.Rational(1, 2)]
    values = [ai*bj for ai in A for bj in B]
    for perm in permutations(range(3)):
        weights = -sum(A[i]*B[j] for i, j in enumerate(perm))/3
        values.extend([sp.expand(weights)]*3)
    for ai in A:
        if values.count(ai) != 1 or values.count(-ai/2) != 8:
            raise ArithmeticError("Initial multiplicities")
    print("Initial values checked for nine product lines and six triples.")


def three_planes():
    """Primitive pairings after division by (-2)^(n-2)."""
    r, s = sp.symbols("r s")
    roots = [r, s, -r-s]
    weights = [1, -sp.Rational(1, 2), -sp.Rational(1, 2)]

    def intersection(shared):
        # The planes meet in dimension n - 2 + shared.
        return -sp.Rational((-2)**(shared+1), 3)

    for k in range(3):
        for j in range(3):
            value = sum(roots[i]*intersection(int(i == k) + int(j == 0))
                        for i in range(3))
            zero(value - 4*roots[k]*weights[j])
    for perm in permutations(range(3)):
        value = sum(roots[i]*intersection(int(perm[i] == 0))
                     for i in range(3))
        zero(value + 2*roots[perm.index(0)])
    print("Three-plane formula checked against all 27 intersections.")


def twelfth():
    denom = 729*Z*(1+Z)**2*(1-3*Z)**6
    zero(sp.invert(denom, 27*Z**2 + 18*Z - 1) - (63 + 351*Z/4)/1024)
    roots = sp.solve(1-18*Z-27*Z**2, Z)
    answer = sum(12/(729*u*(1+u)**2*(1-3*u)**6) for u in roots)
    answer = sp.simplify(answer)
    zero(answer-sp.Rational(405, 512))
    print("Coefficient at order twelve", sp.cancel(answer))


def resultant():
    # m stands for c^6. The factor 729 is 3^6.
    A = (1-18*Z-27*Z**2)*t**3 - 3*p*t*(1+3*Z) + q
    B = 729*Z*(1+Z)**2*(t**2*(1-3*Z)-p)**6 - m
    zero(sp.discriminant(A, Z) - 27*t**2*(16*t**4+4*q*t+3*p**2))
    raw = sp.Poly(sp.resultant(A, B, Z), t)
    if raw.degree() != 51 or raw.LC().free_symbols:
        raise ArithmeticError("Unexpected degree or leading coefficient")
    poly = sp.Poly(sp.cancel(raw.as_expr()/(raw.LC()*t**24)), t)
    if poly.degree() != 27 or poly.LC() != 1 or poly.TC() == 0:
        raise ArithmeticError("Resultant normalisation")
    # At c = 0 each root r contributes r once and -r/2 eight times.
    expected = (t**3-3*p*t+q)*(t**3-3*p*t/4-q/8)**8
    zero(poly.as_expr().subs(m, 0) - expected)
    # One square-free specialisation proves generic separability.
    sample = sp.Poly(poly.as_expr().subs({p: 1, q: 29, m: 1}), t)
    if sp.gcd(sample, sample.diff()).degree() != 0:
        raise ArithmeticError("Repeated roots after specialisation")
    coef = poly.all_coeffs()
    sums = [sp.Integer(27)]
    roots = [3, 0, 6*p]
    for j in range(1, 13):
        sums.append(sp.expand(-j*coef[j]-sum(coef[k]*sums[j-k]
                                                for k in range(1, j))))
        if j >= 3:
            roots.append(sp.expand(3*p*roots[j-2]-q*roots[j-3]))
        base = (1+8*(-sp.Rational(1, 2))**j)*roots[j]
        zero(sums[j]-base-(sp.Rational(405, 512)*m if j == 12 else 0))
    # Directly pair the coefficient vector of the square in (4) with the sums.
    product = (t**3-3*p*t+q)*(t**3-3*p*t/4-q/8)
    square = sp.Poly(product**2, t)
    zero(sum(square.nth(j)*sums[j] for j in range(13)) - 405*m/512)
    print("Normalised resultant of degree 27. Symbolic moments 1 to 12 checked.")
    print("S_2, S_4, S_5 =", sums[2], sums[4], sums[5])
    return sums


def examples(sums):
    values = [sums[i].subs({p: 1, q: 29}) for i in (2, 4, 5)]
    if values != [18, 27, -sp.Rational(1305, 4)]:
        raise ArithmeticError(values)
    if values[2]**2 <= values[1]**2*values[0]:
        raise ArithmeticError("Inconclusive reality test")
    print("Earlier example | moments", values, "| strict obstruction.")
    F = x**3 + x**2*y + y**3 + c*y**2*z
    zero(F.subs({x: x-y, y: 3*y}, simultaneous=True)
             - (x**3 - 3*x*y**2 + 29*y**3 + 9*c*y**2*z))
    # The rational example has roots (1, 2, -3), p = 7/3 and q = 6.
    zero((t-1)*(t-2)*(t+3) - (t**3-7*t+6))
    # The other example has three distinct real roots and no rational root.
    I = sp.Poly(t**3-3*t+1, t)
    if not I.is_irreducible or I.discriminant() <= 0:
        raise ArithmeticError(I)
    print("Change of coordinates and two comparison cases checked.")
    rational, real_only, neither = (True, True), (True, False), (False, False)
    cases = [(sp.Rational(7, 3), 6, 0, rational), (1, 1, 0, real_only),
             (1, 29, 0, neither), (1, 0, 0, rational), (1, 0, 1, neither),
             (0, 1, 0, neither), (1, 1+sp.I, 0, neither)]
    for P, Q, C, expected in cases:
        for scale in (1, sp.I, 1+sp.I):
            test = criterion(P*scale**2, Q*scale**3, C*scale**2)
            if test != expected:
                raise ArithmeticError((P, Q, C, scale, test))
    for scale in (0, 1, 1+sp.I):
        try:
            criterion(scale**2, 2*scale**3, 0)
        except ValueError:
            continue
        raise ArithmeticError("Singular case accepted")
    print("Criterion checked on seven triples at three scalings each.")


if __name__ == "__main__":
    chart()
    initial_values()
    three_planes()
    twelfth()
    examples(resultant())
