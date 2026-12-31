"""Rational checks for the trace calculation.

Use aligned primitive bases e_j and S^{-1}e_j, so the second quadratic
form has entries one seventh of those on the first. Index 0 is g.
Products are in half the cohomological degree. The three numerical
inputs in the tests are formal moments, not claimed cycle data.

>>> [len(basis(k)) for k in range(5)]
[1, 23, 276, 23, 1]
>>> polar_map().det()
-2519424
>>> gap(60)
(48, 127, 16129/16128)
"""

from itertools import combinations_with_replacement
from math import isqrt
import sympy as sp


def require(test):
    if not test:
        raise ArithmeticError("trace check failed")


def basis(k):
    if not k:
        return [()]
    if k == 1 or k == 3:
        return [(0,)*(k-1)+(i,) for i in range(23)]
    if k == 2:
        return list(combinations_with_replacement(range(23), 2))
    if k == 4:
        return [(0,)*4]
    raise ValueError(k)


Q = (0, 1, 3) + (-1, -3)*10


def pair(i, j):
    return Q[i] if i == j else 0


def quartic(v, form):
    x, y, z, t = v
    return (form(x, y)*form(z, t) + form(x, z)*form(y, t)
            + form(x, t)*form(y, z))


def pure(side, v):
    def form(i, j):
        if i == j == 0:
            return 6
        return sp.Rational(pair(i, j), 7**side)
    return quartic(v, form)


def moment(left, right, d, a, c):
    v = tuple(i for i in left+right if i)
    j = right.count(0)
    if not v:
        return (108*d, 108*a, c, 756*a, 5292*d)[j]
    if len(v) == 2:
        return 6*(d, a, 7*d)[j]*pair(*v)
    if len(v) == 4:
        return d*quartic(v, pair)
    return 0


def matrix(rows, cols, f):
    data = {}
    for i, x in enumerate(rows):
        for j, y in enumerate(cols):
            a = f(x, y)
            if a:
                data[i, j] = a
    return sp.SparseMatrix(len(rows), len(cols), data)


def dual(side, k):
    return matrix(basis(4-k), basis(k), lambda x, y: pure(side, x+y)).inv()


def transfers(k, params):
    rows, cols = basis(4-k), basis(k)
    m = matrix(rows, cols, lambda x, y: moment(x, y, *params))
    n = matrix(rows, cols, lambda x, y: moment(y, x, *params))
    return dual(0, k)*m, dual(1, k)*n


def blocks(side, k):
    """Project onto g, gV, g^3 together, and separately onto beta."""
    b = basis(k)
    p = sp.MutableSparseMatrix.zeros(len(b))
    z = p.copy()
    for i, v in enumerate(b):
        if (k in (1, 3) and i == 0) or (k == 2 and v.count(0) == 1):
            p[i, i] = 1
    if k == 2:
        w = sp.MutableSparseMatrix.zeros(len(b), 1)
        w[0] = 1
        for i in range(1, 23):
            w[b.index((i, i))] = sp.Rational(-7**side, 4*Q[i])
        gram = matrix(b, b, lambda x, y: pure(side, x+y))
        require((w.T*gram*w)[0] == 75)
        z = w*w.T*gram/75
    require(p*p == p and z*z == z and (p*z).is_zero_matrix)
    return p, z


def joint(k, m, n, d, a, c):
    """Check both off-diagonal entries of D in the metric of page 24."""
    # The real identification extends S by g2 -> sqrt(7) g1.
    psi = sp.diag(*(sp.sqrt(7)**v.count(0) for v in basis(k)))
    p, z = blocks(0, k)
    core = sp.SparseMatrix.eye(p.rows)-p-z
    diag = d*core + a/sp.sqrt(7)*p + (c-231*d)/525*z
    # Compare before division by the projection degrees d and 49d.
    for diff in (m-diag*psi, psi*n-49*diag):
        require(all(sp.expand(t) == 0 for t in diff.values()))


def returns():
    """Recover both operators from the unnormalised four-linear table."""
    d, a, c = sp.symbols("d a c")
    ranks = []
    for k in range(5):
        m, n = transfers(k, (d, a, c))
        joint(k, m, n, d, a, c)
        row = []
        for side, product in enumerate((m*n, n*m)):
            p, z = blocks(side, k)
            core = sp.SparseMatrix.eye(p.rows)-p-z
            predicted = 49*d*d*core + 7*a*a*p + (c-231*d)**2*z/75**2
            # Expand only nonzero entries of the sparse difference.
            require(all(sp.expand(t) == 0 for t in (product-predicted).values()))
            row.append(tuple(int(b.trace()) for b in (core, p, z)))
        require(row[0] == row[1])
        ranks.append(row[0])
    require(tuple(map(sum, zip(*ranks))) == (299, 24, 1))
    return ranks


def polar_map():
    return polar_system(7)


def polar_test():
    d, a, c = sp.symbols("d a c")
    u, v, w = polar_map()*sp.Matrix([d, a, c])
    # Pass to d=1, a=sqrt(7)+x, c/108=sqrt(7)*a+y.
    r = sp.sqrt(7)
    x, y = sp.symbols("x y")
    det = ((u*w-v*v)/108**2).subs({d: 1, a: r+x, c: 108*(7+r*x+y)})
    expected = (-(57+16*r)*x*x - (16+6*r)*x*y - 3*y*y
                - (112+64*r)*x - (16*r-8)*y)
    require(sp.expand(det-expected) == 0)
    require(polar_map().inv()*sp.Matrix([u, v, w]) == sp.Matrix([d, a, c]))
    return polar_map().det()


def section(params):
    # The two extra insertions are H = A+B. Build the actual 46 by 46 form.
    idx = [(i, s) for s in range(2) for i in range(23)]

    def entry(x, y):
        l = tuple(i for i, side in (x, y) if not side)
        r = tuple(i for i, side in (x, y) if side)
        return sum(mult*moment(l+(0,)*(2-j), r+(0,)*j, *params)
                   for j, mult in enumerate((1, 2, 1)))
    b = matrix(idx, idx, entry)
    d, a, c = params
    recovered = polar_map().inv()*sp.Matrix([b[0, 0], b[0, 23], b[23, 23]])
    require(recovered == sp.Matrix(params))
    rad = sp.SparseMatrix.zeros(46, 22)
    for i in range(1, 23):
        rad[i, i-1], rad[i+23, i-1] = -1, 1
    require((b*rad).is_zero_matrix and b.rank() == 24)
    q = sp.diag(*Q[1:])
    require(recover(b, q, q/7) == (sp.eye(22), 7, params))
    return b.rank(), rad.cols


def gap(D):
    # Keep only integrality and a^2 > 7d^2.
    def candidate(d):
        a = isqrt(7*d*d)+1
        return d, a, sp.Rational(a*a, 7*d*d)
    return min(map(candidate, range(1, D+1)), key=lambda t: t[2])


def rotation():
    tau = sp.Matrix([[-1, -3], [1, -1]])/2
    q = sp.diag(1, 3)
    s = 3*sp.eye(2)+tau
    require(tau**3 == sp.eye(2) and s != s*tau)
    for t in (s, s*tau):
        require(t.T*q*t == 7*q)
    return True


def incidence():
    """Contract two incidence matrices in the basis 1, l, g, primitive."""
    q = sp.diag(*Q[1:])
    s = sp.diag(*([sp.Matrix([[5, -3], [1, 5]])/2]*11))
    require(s.T*q*s == 7*q)
    i = sp.diag(sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])/3, -q.inv())

    def surface(s1, s2, b, t):
        return sp.diag(sp.Matrix([[0, s2, 0], [s1, 0, 0], [0, 0, b]]), t*q*s)

    x, y, b, t, u, v, h, z = sp.symbols("x y b t u v h z")
    d1 = surface(x, y, b, t)
    d2 = surface(u, v, h, z)
    j = sp.trace(d1.T*i*d2*i.T)
    excess = sp.expand(9*j-x*v-y*u-b*h)
    require(excess == 1386*t*z)
    zero = excess.subs({t: 0, z: 0})
    a = sp.Symbol("a")
    # Two cuts by A at the cyclic pair, from the mixed block of (9).
    k = moment((0, 0, 1), (1,), 60, a, 0)/sp.Integer(Q[1])
    start = excess.subs({t: k, z: k})
    require((zero, k, start) == (0, 360, 179625600))
    return excess, zero, start


def congruences():
    # m = -6 mod 18. Check the (u^2,u^2) intersection as a polynomial.
    d, j, l, c = sp.symbols("d j l c")
    a = d+3*l
    m = -6+18*j
    xy = 5*m/2
    require(sp.expand(xy-3).subs(j, 0) % 9 == 0)
    require(sp.expand(xy).coeff(j) % 9 == 0)
    mixed = c + 6*7*d*m + 6*d*7*m + 24*a*xy + d*(7*m*m+2*xy*xy)
    residue = sp.Poly(mixed-c+36*(a-d), d, j, l)
    require(all(v % 81 == 0 for v in residue.coeffs()))


def lattice_gap():
    """Check all integer triples in the improved bound on page 21."""
    triples = []
    for d in range(1, 61):
        for a in range(isqrt(7*d*d)+1, 3*d):
            if (a-d) % 3:
                continue
            lower = isqrt(7*(108*a)**2)+1
            upper = 108*a*a//d
            for c in range(lower, upper+1):
                if (c-36*(a-d)) % 81 == 0 and (c-231*d) % 75 == 0:
                    triples.append((sp.Rational(a*a, 7*d*d), d, a, c))
    best = min(triples)
    require(best == (sp.Rational(19321, 18928), 52, 139, 39987))
    return len(triples), best


def polar_system(m):
    return sp.Matrix([[108, 216, 1], [0, 108*(1+m), 2],
                      [108*m*m, 216*m, 1]])


def recover(b, q1, q2):
    """Read T, m, (d,a,c) from a section, in bases g1,V1,g2,V2.

    q1 and q2 are the primitive Gram matrices. This is a decoder under
    Theorem 12, not an existence test for an effective representative.
    At m = 1 leave the three moments unspecified.
    """
    if b.shape != (46, 46) or b != b.T:
        raise ValueError("expected a symmetric 46 by 46 section")
    x = b[1:23, 1:23]
    y = b[1:23, 24:46]
    z = b[24:46, 24:46]
    if not x.det() or not z.det():
        raise ValueError("degenerate primitive diagonal block")
    t = x.inv()*y
    if y.T*t != z:
        raise ValueError("primitive radical is not a full graph")
    gram = t.T*q1*t
    m = (q2.inv()*gram).trace()/22
    if m <= 0 or gram != m*q2:
        raise ValueError("expected a positive similarity")
    if m == 1:
        return t, m, None
    polar = sp.Matrix([b[0, 0], b[0, 23], b[23, 23]])
    data = tuple(polar_system(m).inv()*polar)
    d, a, c = data
    if x != 6*((1+m)*d+2*a)*q1:
        raise ValueError("inconsistent primitive scale")
    return t, m, data


def decode_test():
    m = sp.symbols("m")
    require(sp.factor(polar_system(m).det()+108**2*(m-1)**3) == 0)
    q = sp.diag(*Q[1:])
    tau = sp.diag(*([sp.Matrix([[-1, -3], [1, -1]])/2]*11))
    s = 3*sp.eye(22)+tau

    def example(t, m, data):
        # Build the section in unaligned bases with a genuine mixed block.
        d, a, c = data
        scale = 6*((1+m)*d+2*a)
        u, v, w = polar_system(m)*sp.Matrix(data)
        b = sp.diag(u, scale*q, w, scale*t.T*q*t)
        b[0, 23] = b[23, 0] = v
        b[1:23, 24:] = scale*q*t
        b[24:, 1:23] = scale*t.T*q
        return b

    data = (60, 180, 55080)
    b = example(s, 7, data)
    twist = example(s*tau, 7, data)
    require(b != twist)
    require(recover(b, q, q) == (s, 7, data))
    require(recover(twist, q, q) == (s*tau, 7, data))
    # Other formal inputs. The first has no degree, the second is a diagonal.
    require(recover(example(sp.eye(22)-tau, 3, (0, 1, 200)), q, q)
            == (sp.eye(22)-tau, 3, (0, 1, 200)))
    require(recover(example(sp.eye(22), 1, (1, 1, 108)), q, q)
            == (sp.eye(22), 1, None))
    b[24, 24] += 1
    try:
        recover(b, q, q)
    except ValueError as err:
        require("full graph" in str(err))
    else:
        raise ArithmeticError("accepted a partial graph")
    return True


def main():
    print("Core, first complement, second complement by degree", returns())
    print("Both off-diagonal entries of the joint operator checked")
    print("Polar determinant", polar_test())
    for test in ((60, 180, 55080), (48, 127, 36290), (1, 8, 3456)):
        print("Formal moments", test, "rank and nullity", section(test))
    print("Minimum from the integer bound only", gap(60))
    print("Section decoder, twist, zero degree, diagonal, rejection", decode_test())
    print("Distinct identifications with equal multiplier", rotation())
    print("Bilinear excess, product, cyclic cut", incidence())
    congruences()
    print("Numerical triples below a = 3d and minimum", lattice_gap())


if __name__ == "__main__":
    main()
