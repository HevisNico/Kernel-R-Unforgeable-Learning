"""Exact examples for What does low rank imply? Python 3.10+ and SymPy."""

from fractions import Fraction

import sympy as sp


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    return result


def series(d, variables):
    """Hilbert series of a regular sequence of partials."""
    result = [1]
    for _ in range(variables):
        result = multiply(result, [1]*(d-1))
    return result


def basis(count, total, cap):
    """Monomials in count variables, with each exponent at most cap."""
    if count == 0:
        if total == 0:
            yield ()
        return
    for i in range(max(0, total-(count-1)*cap), min(total, cap)+1):
        for powers in basis(count-1, total-i, cap):
            yield (i,) + powers


def rank(rows):
    """Sparse row elimination over the rationals."""
    pivots = {}
    for items in rows:
        row = {i: Fraction(c) for i, c in enumerate(items) if c}
        while row:
            i = min(row)
            coefficient = row[i]
            if i not in pivots:
                pivots[i] = {j: c/coefficient for j, c in row.items()}
                break
            for j, c in pivots[i].items():
                value = row.get(j, 0) - coefficient*c
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    return len(pivots)


def moment(powers, d, sign):
    """Sum or difference of the two graph substitutions."""
    m = len(powers)//2
    x, y = powers[:m], powers[m:]
    z = (y[1], y[0]) + y[2:]

    def coefficient(t):
        return int(all(a+b == d-2 for a, b in zip(x, t)))

    return coefficient(y) + sign*coefficient(z)


def direct(d, m, sign):
    """Reduce all product tables in the Fermat monomial basis.

    >>> direct(3, 2, 1)
    [1, 3, 1]
    >>> direct(4, 2, -1)
    [1, 3, 4, 3, 1]
    """
    K = m*(d-2)
    result = []
    for i in range(K+1):
        columns = list(basis(2*m, K-i, d-2))
        rows = ([moment(tuple(a+b for a, b in zip(u, v)), d, sign)
                 for v in columns] for u in basis(2*m, i, d-2))
        result.append(rank(rows))
    return result


def examples():
    for d, m, sign, small, end in [
        (3, 6, 1, [1, 3, 1], (1,)*6+(0,)*6),
        (4, 4, -1, [1, 3, 4, 3, 1], (2, 0, 2, 2, 2, 0, 0, 0))
    ]:
        require(direct(d, 2, sign) == small, "First two pairs")
        expected = multiply(small, series(d, m-2))
        actual = direct(d, m, sign)
        require(actual == expected and actual[d] == 26, "Full ranks")
        require(moment(end, d, sign) == (2 if d == 3 else -1), "End")
        if d == 4:
            require(moment((2,)*4+(0,)*4, d, sign) == 0, "Original split")
        plane = series(d, m)[d]
        print(f"Degree {d} | full ranks {actual} | plane {plane} | "
              f"extra {actual[d]-plane} | end {moment(end, d, sign)}")

    def value(indices):
        return moment(tuple(indices.count(i) for i in range(4)), 4, -1)

    monomials = ['00', '01', '02', '11', '12', '22']
    matrix = sp.Matrix([[value(tuple(map(int, a+b))) for a in monomials]
                        for b in monomials])
    require(matrix.tolist() == [[0, 0, 0, 0, -1, -1], [0, 0, -1, 0, 1, 0],
                                [0, -1, -1, 1, 0, 0], [0, 0, 1, 0, 0, 1],
                                [-1, 1, 0, 0, 1, 0], [-1, 0, 0, 1, 0, 0]],
            "Displayed matrix")
    selected = [0, 1, 2, 4]
    linear = sp.Matrix([[value(u+(i,)) for i in range(3)]
                        for u in [(0, 0, 1), (0, 0, 2), (0, 1, 2)]])
    require(matrix.rank() == 4 and matrix.extract(selected, selected).det() == 1
            and linear.det() == 1, "Quartic minors")
    print("Quartic after eliminating one variable | minors 1 and 1")
def separation(d, r, s, t):
    """Test a shared set of t variables with pure powers as relations.

    >>> separation(3, 2, 2, 2)
    [0, 0, 1, 2, 1, 0, 0]
    """
    cap = d-2
    K = (r+s+t)*cap
    result = []
    for i in range(K+1):
        right = list(basis(s+t, K-i, cap))

        def entry(u, v):
            return int(all(e == cap for e in u[:r]+v[:s]) and
                       all(x+y == cap for x, y in zip(u[r:], v[s:])))

        result.append(rank(([entry(u, v) for v in right]
                            for u in basis(r+t, i, cap))))
    return result


def counts():
    checked = 0
    for d, m in [(3, 6), (4, 4)]:
        for r in range(m+1):
            for s in range(m+1-r):
                t = m-r-s
                profile = separation(d, r, s, t)
                expected = [0]*(r*(d-2))+series(d, t)+[0]*(s*(d-2))
                require(profile == expected, "Separate ranks")
                require(sum(profile) == (d-1)**t, "Total rank")
                require((profile == profile[::-1]) == (r == s), "Equal groups")
                checked += 1
                if d == 3 and r == s:
                    print(f"Six plus six | r = {r}, t = {t} | {profile}")
    print(f"Separate rank examples | {checked}")


def surface():
    """Verify the anticanonical equation on the affine chart and its six lines."""
    X, Z, a, x, y, z, w = sp.symbols("X Z a x y z w")
    points = range(1, 7)
    polynomial = sp.prod(a-i for i in points)
    b = a+7

    def lift(value):
        terms = sp.Poly(value, a).terms()
        require(all(k % 3 + k//3 <= 3 for (k,), _ in terms), "Cubic lift")
        return sum(c*X**(k % 3)*(-Z)**(k//3) for (k,), c in terms)

    U, V, T = [lift(polynomial*g) for g in (b, 1, -b**3)]
    W = X**3+Z
    Q = (-z**2-119*x*z-8071*x**2-588*y*z+62049*y**2
         + w*(14220388*x-36484812*y+247156*z))
    f = x**3+y*y*z+w*Q
    require(f.subs({x: U, y: V, z: T, w: W}).expand() == 0, "Surface")
    for i in points:
        slope = i+7
        pt = {X: i, Z: -i**3}
        require(all(e.subs(pt) == 0 for e in (U, V, T, W)), "Base point")
        du, dv, dt = (sp.diff(e, Z).subs(pt) for e in (U, V, T))
        x0 = slope*y+(du-slope*dv)*w
        z0 = -slope**3*y+(dt+slope**3*dv)*w
        require(f.subs({x: x0, z: z0}).expand() == 0, "Exceptional line")
        first = sp.cancel((f-f.subs(x, x0))/(x-x0))
        second = sp.cancel(f.subs(x, x0)/(z-z0))
        det = sp.Matrix([x-x0, first, z-z0, second]).jacobian([x, y, z, w])
        require(sp.expand(det.subs({y: 0, w: 0}).det()+3*slope*x*z) == 0,
                "Ordered pairs")
    gram = sp.Rational(2, 3)*(3*sp.eye(6)+sp.ones(6))
    v = sp.Matrix(list(points))
    require(gram*v == 2*sp.Matrix(list(range(8, 14))), "Coefficients")
    require((v.T*gram*v)[0] == 476, "Primitive square")
    print("Cusp | 6 lines | coefficients 1 to 6 | square in dimension four 476")


if __name__ == "__main__":
    examples()
    counts()
    surface()
