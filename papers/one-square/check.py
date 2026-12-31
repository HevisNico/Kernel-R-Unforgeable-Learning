"""Exact checks for one square. Run with Python 3 and the standard library.

>>> exterior()
6750
>>> periods()
(20, 20)
>>> residual(22)
(2, 1, 2)
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def require(test):
    if not test:
        raise ArithmeticError("identity failed")


def add(x, y):
    return tuple(i+j for i, j in zip(x, y))


def scale(a, x):
    return tuple(a*i for i in x)


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def rank(rows):
    pivots = {}
    for row in rows:
        v = tuple(map(Q, row))
        for i in sorted(pivots):
            if v[i]:
                v = add(v, scale(-v[i], pivots[i]))
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            pivots[j] = scale(1/v[j], v)
    return len(pivots)


# Sparse forms in the increasing exterior basis, with left contraction.
def contract(v, form):
    result = {}
    for word, a in form.items():
        for j, i in enumerate(word):
            key = word[:j] + word[j+1:]
            result[key] = result.get(key, 0) + (-1)**j * v[i] * a
    return result


def wedge(f, form):
    result = {}
    for word, a in form.items():
        for i, x in enumerate(f):
            if i not in word:
                key = tuple(sorted((i,) + word))
                j = key.index(i)
                result[key] = result.get(key, 0) + (-1)**j * x * a
    return result


def exterior():
    # The differences are affine in b_i after cancellation of b_i^2.
    # In each of df, c_ij and c_jk the total degree is at most two.
    # The simplex of lattice points of size two determines a quadratic.
    points = [(0,)*4] + basis(4)
    grid = [add(u, v) for u, v in combinations_with_replacement(points, 2)]
    top = (0, 1, 2, 3)
    omega = {top: 1}
    count = 0
    for f, u, v, bi in product(grid, grid, grid, (0, 1)):
        bj = bi + dot(f, u)
        bk = bj + dot(f, v)

        def edge(b, c, w):
            form = contract(w, {top: b+c})
            require(wedge(f, form) == {top: c*c-b*b})
            return form

        ij = edge(bi, bj, u)
        jk = edge(bj, bk, v)
        ik = edge(bi, bk, add(u, v))
        delta = {k: jk[k]-ik[k]+ij[k] for k in ij}
        # Operators compose right to left. Reversing them changes the sign.
        require(delta == wedge(f, contract(u, contract(v, omega))))
        require(delta == wedge(f, contract(v, contract(u, {top: -1}))))
        count += 1
    return count


def form(x, y):
    # Ten copies of the A2 form in the simple root basis.
    return sum(a*(2*c-d) + b*(2*d-c)
               for a, b, c, d in zip(x[::2], x[1::2], y[::2], y[1::2]))


def similarity(x):
    # 3I plus the order-three rotation (a,b) -> (-b,a-b).
    return tuple(t for a, b in zip(x[::2], x[1::2]) for t in (3*a-b, a+2*b))


def period_pair(z):
    x, y = z[:20], z[20:]
    # The two isotropic vectors have bottom coefficients -q/2.
    # S sends the top vector to the top vector and the dual bottom to
    # seven times the dual bottom. Each top-bottom pairing is one.
    a = -Q(form(x, x), 2)
    b = -Q(form(y, y), 2)
    return a + form(x, similarity(y)) + 7*b


def periods():
    e = basis(20)
    for x, y in product(e, repeat=2):
        require(form(similarity(x), similarity(y)) == 7*form(x, y))
    graph = [similarity(y) + y for y in e]
    z = basis(40)
    delta = [add(v[:20], scale(-1, similarity(v[20:]))) for v in z]
    gram = [[form(x, y) for y in delta] for x in delta]
    hessian = [[period_pair(add(u, v))-period_pair(u)-period_pair(v)
                for v in z] for u in z]
    require(hessian == [list(scale(-1, row)) for row in gram])
    require(all(dot(row, v) == 0 for row in hessian for v in graph))
    result = rank(hessian), rank(graph)
    require(result == (20, 20))
    return result


def residual(d):
    """Coordinate model only. The last d-20 coordinates survive in W/U."""
    n = d+2
    e = basis(n)
    u = [add(e[0], e[1])]
    dual = [add(e[0], scale(-1, e[1]))]
    velocities = e[2:22]
    v = u + velocities
    q = (1, -1) + (1,)*d
    weights = [q, q[:22] + tuple(range(1, d-19))]
    require(n-rank(u)-rank(dual) == d and rank(v)-rank(u) == 20)

    def diagonal(w, x):
        return tuple(a*b for a, b in zip(w, x))

    equations = dual + [diagonal(w, x) for w in weights for x in v]
    tail = e[22:]
    require(all(dot(a, x) == 0 for a in equations for x in u+tail))
    require(n-rank(equations) == rank(u+tail))
    # On W/U the forms are linear in the coordinate squares. Over C
    # the squaring map is onto, so full column rank is equivalent to
    # having no common nonzero zero. At d=22 one form alone misses (1,i).
    squares = [[dot(x, diagonal(w, x)) for x in tail] for w in weights]
    result = len(tail), rank(squares[:1]), rank(squares)
    require(result == (d-20, min(1, d-20), d-20))
    return result


def main():
    print("Exterior tests on the quadratic interpolation grids", exterior())
    print("Hessian rank and dimension of its graph radical", periods())
    print("Coordinate model: N-r-r', dim(W/U), ranks on squares with one and two forms")
    for d in (20, 21, 22):
        print(d, *residual(d))


if __name__ == "__main__":
    main()
