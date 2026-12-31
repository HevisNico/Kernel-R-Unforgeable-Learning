"""Exact local algebra tests. Run with Python 3.10 or later."""

from itertools import product

from curve_checks import Span


def require(condition):
    if not condition:
        raise ArithmeticError("period test failed")


def monomials(d):
    return [t + (d - sum(t),) for t in product(range(d + 1), repeat=3)
            if sum(t) <= d]


def mul(f, g):
    return [(v*w, tuple(a+b for a, b in zip(i, j)))
            for v, i in f for w, j in g]


def sextic(t):
    """F = (x^3 + t*x*y^2)^2 + y^6 + z^6 + w^6 in four ordinary variables.

    >>> sextic(1)
    (68, 16, 19, 33, 35, 42)
    """
    # On y=1 a singularity requires (x^3 + t*x)^2 = -1 at a critical
    # point, forcing 4t^3 = 27. The chart y=0 has no singular point.
    require(4*t**3 != 27)
    f = [(1, (3, 0, 0, 0)), (t, (1, 2, 0, 0))]
    px = [(3, (2, 0, 0, 0)), (t, (0, 2, 0, 0))]
    F = mul(f, f) + [(1, m) for m in monomials(6) if 6 in m[1:]]
    jacobian = []
    for axis in range(4):
        deriv = []
        for v, m in F:
            if m[axis]:
                a = list(m)
                a[axis] -= 1
                deriv.append((v*m[axis], tuple(a)))
        jacobian.append(deriv)

    def quotient(d):
        idx = {m: j for j, m in enumerate(monomials(d))}
        space = Span(len(idx))

        def add(polys):
            for poly in polys:
                row = [0]*len(idx)
                for v, m in poly:
                    row[idx[m]] += v
                space.add(row)
            return space.rank()

        jdim = add(mul(partial, [(1, m)]) for partial in jacobian
                   for m in monomials(d - 5))
        return len(idx) - jdim, lambda polys: add(polys) - jdim

    # Vary H(u,y,z,w) of weight six and P of ordinary degree three.
    h = [[(1, m)] for m in monomials(6) if m[0] == 0]
    h += [mul(f, [(1, m)]) for m in monomials(3) if m[0] == 0]
    h.append(mul(f, f))
    g = [mul(f, [(1, m)]) for m in monomials(3)]
    rd, tangent = quotient(6)
    require(tangent(g) == 16)
    natural = tangent(h)
    r8, image = quotient(8)
    require(r8 == 85)
    require(image(mul(px, a) for a in g) == 0)
    inv = image(mul(px, a) for a in h)
    rank = image(mul(px, [(1, m)]) for m in monomials(6))
    result = rd, rd-rank, inv, rank-inv, natural, rank-inv+9
    require(result == (68, 16, 19, 33, 35, 42))
    return result


def lattice(d):
    """Isotropic basis of 2U + 2E8(-1) + <-2d> and missing coordinates.

    >>> lattice(1)
    21
    """
    n = 21
    g = [[0]*n for _ in range(n)]
    for j in (0, 2):
        g[j][j+1] = g[j+1][j] = 1
    for start in (4, 12):
        for i in range(start, start+8):
            g[i][i] = -2
        for a, b in [(i, i+1) for i in range(6)] + [(2, 7)]:
            g[start+a][start+b] = g[start+b][start+a] = 1
    g[-1][-1] = -2*d

    def dot(u, v):
        return sum(a*g[i][j]*b for i, a in enumerate(u) if a
                   for j, b in enumerate(v) if b)

    basis = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(2, n):
        basis[j][0], basis[j][1] = 1, -g[j][j]//2
    require(all(dot(v, v) == 0 for v in basis))
    require(all(v[j] == 1 and not any(v[j+1:])
                for j, v in enumerate(basis)))

    # w = e1+f1 + i(e2+f2). Use pairs of integers for complex data.
    real, imag = [1, 1] + [0]*19, [0, 0, 1, 1] + [0]*17
    require(dot(real, real) == dot(imag, imag) == 2 and dot(real, imag) == 0)

    def coordinates(u):
        return [u[0]-sum(u[2:]),
                u[1]-sum(a*v[1] for a, v in zip(u[2:], basis[2:]))] + u[2:]

    for j, v in enumerate(basis):
        a, b = coordinates(real)[j], coordinates(imag)[j]
        x = [r-a*q for r, q in zip(real, v)]
        y = [s-b*q for s, q in zip(imag, v)]
        A, B = dot(x, v), dot(y, v)
        require(A*A + B*B)
        require(dot(x, x)-dot(y, y) + 2*(a*A-b*B) == 0)
        require(2*dot(x, y) + 2*(a*B+b*A) == 0)
    return n


if __name__ == "__main__":
    print("Sextics: tangent, kernel, target, normal, cover, threshold")
    for t in (0, 1, -1, 2):
        print("t =", t, sextic(t))
    print("K3 missing coordinates checked", sum(lattice(d) for d in range(1, 65)))
