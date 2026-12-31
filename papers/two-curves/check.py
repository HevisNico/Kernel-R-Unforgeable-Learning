"""Small exact checks for Can two elliptic curves give seven?

The finite field examples only test individual formulas.
No external packages are required.

>>> add((0, 1), (0, 66))
>>> mul(3, (0, 1)) is None
True
>>> degrees(3, 1)
(60, 2940)
>>> weights(7)
[(2, 1)]
"""

from collections import Counter
from itertools import permutations, product

P = 67
Point = tuple[int, int] | None


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def degrees(a, b):
    """Projection degrees under the hypotheses of Theorem 1."""
    n = a * a - a * b + b * b
    if (a + b) % 3 != 1 or n <= 1:
        raise ValueError("the hypotheses on the multiplier fail")
    return 60, 60 * n**2


def add(a: Point, b: Point) -> Point:
    """Group law on Y^2 = X^3 + 1, with None at infinity."""
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (v + y) % P == 0:
        return None
    if x == u:
        slope = 3 * x**2 * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope**2 - x - u) % P
    return z, (slope * (x - z) - y) % P


def mul(n: int, a: Point) -> Point:
    if n < 0:
        raise ValueError(n)
    out = None
    for _ in range(n):
        out = add(out, a)
    return out


def tau(a: Point, root: int) -> Point:
    if a is None:
        return None
    return root * a[0] % P, a[1]


def image(a: Point, root: int) -> Point:
    return add(mul(3, a), tau(a, root))


def elliptic():
    points = [None] + [(x, y) for x, y in product(range(P), repeat=2)
                       if (x**3 + 1 - y**2) % P == 0]
    roots = [r for r in range(P) if (r*r + r + 1) % P == 0]
    require(len(points) == 84 and len(roots) == 2)
    root, = [r for r in roots if sum(image(a, r) is None for a in points) == 7]
    counts = Counter(image(a, root) for a in points)
    require(set(counts.values()) == {7})
    fixed = [a for a in points if tau(a, root) == a]
    require(len(fixed) == 3)
    for a in points:
        b = image(a, root)
        require(b in points)
        require(image(b, root**2) == mul(7, a))
        for o in fixed:
            require(image(add(a, o), root) == add(b, o))
    kernel = [a for a in points if a and image(a, root) is None]
    constant, = {pow(a[0], 3, P) for a in kernel}
    require(constant not in (0, P - 1))
    require(len([a for a in points if a and pow(a[0], 3, P) == constant]) == 6)
    return points, root, constant


def chart(a):
    """Binary restriction U^3 = s^3 - s."""
    inv = pow(a[1], -1, P)
    return inv, -a[0] * inv % P


def line(a, b):
    """Return s,t,D,G,U,V for C = z^3 - z(x^2+y^2)."""
    (s, u), (t, v) = chart(a), chart(b)
    d = (3 * u**2 * v - (3*s*s - 1)*t) % P
    g = (3 * u * v**2 - (3*t*t - 1)*s) % P
    # Four distinct evaluations determine the binary cubic.
    for x, y in ((1, 0), (0, 1), (1, 1), (1, -1)):
        z, w, h = s*x + t*y, d*x + g*y, u*x + v*y
        require((w*x*y + z**3 - z*(x*x+y*y) - h**3) % P == 0)
    return s, t, d, g, u, v


def skew(points, root):
    eligible = [a for a in points if a and a[1]
                and image(a, root) and image(a, root)[1]]
    total = nonzero = 0
    first = None
    for a, b in product(eligible, repeat=2):
        vals = []
        for j in range(3):
            c = tau(a, root**j)
            before = line(c, b)
            after = line(image(c, root), image(b, root))
            s, t, d, g, u, v = before
            ss, tt, dd, gg, uu, vv = after
            det = ((ss-s)*(gg-g) - (tt-t)*(dd-d)) % P
            vals.append(det)
            if j == 0:
                expected = -3*(tt-t)*(uu**2*vv-u**2*v)
                total += 1
                nonzero += int(det != 0)
                if det and not first:
                    first = before, after, det
        require((sum(d * root**j for j, d in enumerate(vals)) - 3*expected) % P == 0)
    require(nonzero > 0)
    return total, nonzero, first


def coefficients(x, order):
    """Series for the flag w^2 v + wxy + x^2 z + x z^2 + z^3 + y^3."""
    def plus(*terms):
        return [sum(entries) for entries in zip(*terms)]

    def scale(a, k):
        return [k*t for t in a]

    def times(a, b):
        return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(order+1)]

    zero = [0]*(order+1)
    one = [1]+zero[1:]
    z = [0, 1]+zero[2:]
    y = scale(plus(scale(times(x, z), 2), times(z, z)), -1)
    # Expanding the Hessian on the v row and column leaves this minor.
    a = scale(plus(x, z), 2)
    mat = [[scale(z, 2), one, a],
           [one, scale(y, 6), zero],
           [a, zero, plus(scale(x, 2), scale(z, 6))]]
    det = zero
    for perm in permutations(range(3)):
        inv = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        term = one
        for i, j in enumerate(perm):
            term = times(term, mat[i][j])
        det = plus(det, scale(term, (-1)**inv))
    cubic = plus(times(times(x, x), z), times(x, times(z, z)),
                 times(z, times(z, z)), times(y, times(y, y)))
    return det, plus(times(x, y), scale(cubic, 2))


def local(order=7):
    x = [0]*(order+1)
    for i in range(1, order+1):
        # The linear coefficient of x in the minor is -2.
        entry = coefficients(x, order)[0][i]
        require(entry % 2 == 0)
        x[i] = entry//2
    det, equation = coefficients(x, order)
    require(not any(det) and equation[:4] == [0, 0, 0, -1])
    return x, equation


def weights(d):
    return [(i, (d-2*i)//3) for i in range(d//2 + 1) if (d-2*i) % 3 == 0]


def graded(n, limit):
    """Compare the pole basis after clearing the orbits with the Veronese."""
    for j in range(limit+1):
        pole_basis = [(i, b) for b in (0, 1) for i in range(n*j//2 + 1)
                      if 2*i+3*b <= n*j and (j-2*i-3*b) % 6 == 0]
        require(len(pole_basis) == len(weights(n*j)))
    return [len(weights(n*j)) for j in range(9)]



# Independent flag example in characteristic 67.
# Variables in order w, x, y, z, v. The line is y = z = v = 0.
def monomials(degree, size=5):
    if size == 1:
        yield (degree,)
    else:
        for i in range(degree, -1, -1):
            for tail in monomials(degree-i, size-1):
                yield (i, *tail)


def sum_exp(a, b):
    return tuple(i+j for i, j in zip(a, b))


def partial(poly, i):
    return {(*m[:i], m[i]-1, *m[i+1:]): (m[i]*c) % P
            for m, c in poly.items() if m[i]}


def hessian(poly):
    matrix = [[partial(partial(poly, i), j) for j in range(5)] for i in range(5)]
    out = Counter()
    for perm in permutations(range(5)):
        inv = sum(perm[i] > perm[j] for i in range(5) for j in range(i+1, 5))
        terms = {(0,)*5: (-1)**inv}
        for i, j in enumerate(perm):
            buf = Counter()
            for a, ca in terms.items():
                for b, cb in matrix[i][j].items():
                    buf[sum_exp(a, b)] += ca*cb
            terms = buf
        out.update(terms)
    return {m: c % P for m, c in out.items() if c % P}


def reduce_row(row, pivots):
    for i, pivot in pivots.items():
        factor = row[i]
        if factor:
            row = [(x-factor*y) % P for x, y in zip(row, pivot)]
    return row


def echelon(rows):
    # Dictionary insertion order records the elimination order.
    pivots = {}
    for row in rows:
        rem = reduce_row(row, pivots)
        for i, value in enumerate(rem):
            if value:
                scale = pow(value, -1, P)
                pivots[i] = [x*scale % P for x in rem]
                break
    return pivots


def quotient(equations, degree):
    index = {m: i for i, m in enumerate(monomials(degree))}
    rows = []
    for poly in equations:
        for factor in monomials(degree - sum(next(iter(poly)))):
            row = [0]*len(index)
            for exp, c in poly.items():
                row[index[sum_exp(exp, factor)]] = c
            rows.append(row)
    pivots = echelon(rows)
    free = [m for m in index if index[m] not in pivots]

    def project(poly):
        row = [0]*len(index)
        for exp, c in poly.items():
            row[index[exp]] = c
        rem = reduce_row(row, pivots)
        return [rem[index[m]] for m in free]

    return free, project


def matrix_product(a, b):
    cols = list(zip(*b))
    return [[sum(i*j for i, j in zip(row, col)) % P for col in cols] for row in a]


def inverse(mat):
    n = len(mat)
    rows = [r[:] + [int(i == j) for j in range(n)] for i, r in enumerate(mat)]
    pivots = echelon(rows)
    require(set(pivots) == set(range(n)))
    for i in reversed(list(pivots)):
        for j, row in pivots.items():
            if j != i and row[i]:
                pivots[j] = [(x-row[i]*y) % P for x, y in zip(row, pivots[i])]
    return [pivots[i][n:] for i in range(n)]


def trace_rank(a, b):
    """Rank of (tr(B A^(i+j))) for 0 <= i,j < 60."""
    small = [b]
    for _ in range(9):
        small.append(matrix_product(small[-1], a))
    step = a
    for _ in range(9):
        step = matrix_product(step, a)
    large = [[int(i == j) for j in range(60)] for i in range(60)]
    moments = []
    for _ in range(12):
        trans = list(zip(*large))
        for mat in small:
            moments.append(sum(u*v for r, s in zip(mat, trans)
                               for u, v in zip(r, s)) % P)
        large = matrix_product(large, step)
    return len(echelon([moments[j:j+60] for j in range(60)]))


def polars():
    coeff = [17, 26, 13, 30, 45, 54, 51, 36, 7, 42, 33, 61, 43, 52, 41,
             8, 21, 28, 63, 23, 15, 44, 16, 11, 62, 18, 19, 58, 31, 12, 35]
    support = [m for m in monomials(3) if any(m[2:])]
    require(len(support) == len(coeff))
    f = dict(zip(support, coeff))
    eq = [f, hessian(f), partial(f, 0), partial(f, 1)]
    basis, _ = quotient(eq, 8)
    target, proj = quotient(eq, 9)
    require(len(basis) == len(target) == 60)

    def action(linear):
        return [proj({sum_exp(m, unit): c for unit, c in zip(monomials(1), linear)})
                for m in basis]

    h = action([1, 2, 1, 3, 5])
    dual = inverse(h)
    identity = matrix_product(h, dual)
    require(all(x == int(i == j) for i, row in enumerate(identity)
                for j, x in enumerate(row)))
    a = matrix_product(action([1, 5, 8, 9, 12]), dual)
    v = matrix_product(action([0, 0, 0, 0, 1]), dual)
    normal = [matrix_product(action(row[:5]), dual) for row in identity[2:5]]
    thick = []
    for i in range(3):
        for j in range(i, 3):
            ij = matrix_product(normal[i], normal[j])
            for k in range(j, 3):
                thick.extend(matrix_product(ij, normal[k]))
    return (len(basis), len(target), 60-len(echelon(thick)),
            trace_rank(a, identity), trace_rank(a, v))


if __name__ == "__main__":
    pts, omega, c = elliptic()
    print("Field, root, number of points, kernel orbit constant:", P, omega, len(pts), c)
    print("Eligible pairs, skew pairs, first lines and determinant:", skew(pts, omega))
    print("Local series x and 2f - f_w:", local())
    polar = polars()
    require(polar == (60, 60, 15, 50, 45))
    print("Polar dimensions, thickened line length, trace ranks:", polar)
    print("Projection degrees:", degrees(3, 1))
    for norm in (7, 13, 19, 25, 31):
        print(f"Norm {norm}, tested through 120, first nine dimensions:", graded(norm, 120))
