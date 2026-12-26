"""Finite checks for the five lines calculation.

>>> variation()
(40, 44, 68)
>>> surface()
(16, 5, 32)
>>> small_degrees()
[(83, -1, 11, 43, 3456), (83, 1, 7, 43, 3456)]
"""

from itertools import combinations_with_replacement, product
from math import prod, isqrt

import sympy as sp

X = sp.symbols("x y z w")
x, y, z, w = X


def require(test):
    if not test:
        raise ArithmeticError("check failed")


def monomials(degree):
    return [prod(t) for t in combinations_with_replacement(X, degree)]


def rank(columns, p):
    """Sparse column reduction in lexicographic order at a prime p."""
    pivots = {}
    for f in columns:
        r = sp.Poly(f, X).as_dict()
        while r:
            k = min(r)
            c = int(r[k]) % p
            if not c:
                del r[k]
                continue
            if k not in pivots:
                inv = pow(c, -1, p)
                pivots[k] = {j: int(a)*inv % p for j, a in r.items() if a % p}
                break
            for j, a in pivots[k].items():
                r[j] = (int(r.get(j, 0))-c*a) % p
    return len(pivots)


def variation():
    """Lower bounds from one polynomial specialisation in characteristic 101."""
    q, r, c = w*w, w*y, x**3+y**3+z**3
    a = sp.Matrix([[x, y, q], [y, z, r], [q, r, c]])
    b = a.adjugate()
    f = a.det().expand()
    h = (2*b[0, 0]*q.diff(w)+2*b[0, 1]*r.diff(w)+b[0, 2]*c.diff(w)).expand()
    # Check the derivative directly by moving the marked line in the cubic.
    s, t, e = sp.symbols("s t e")
    cubic = s*s*x+2*s*t*y+t*t*z+2*s*q+2*t*r+c
    velocity = cubic.subs(w, w+e*s).diff(e).subs(e, 0)
    da = sp.Matrix([[2*q.diff(w), r.diff(w), c.diff(w)/2],
                    [r.diff(w), 0, 0], [c.diff(w)/2, 0, 0]])
    v = sp.Matrix([s, t, 1])
    require(sp.expand((v.T*da*v)[0]-velocity) == 0)
    require(sp.expand((a+e*da).det().diff(e).subs(e, 0)-h) == 0)

    j = [u*f.diff(v) for v in X for u in monomials(2)]
    all_columns = [b[i, k]*m for i in range(3) for k in range(i, 3)
                   for m in monomials(2+(i == 2)+(k == 2))]
    require(len(monomials(6)) == 84 and len(j) == 40)
    table = (rank(j, 101), rank(j+[u*h for u in X], 101),
             rank(j+all_columns, 101))
    require(table == (40, 44, 68))
    return table


def surface():
    """All lines on the blow-up of the plane in six general points."""
    h, *e = [sp.eye(7).col(i) for i in range(7)]
    a = 3*h-sum(e, sp.zeros(7, 1))
    g = sp.diag(1, *([-1]*6))

    def pair(u, v):
        return (u.T*g*v)[0]

    lines = e+[h-e[i]-e[j] for i in range(6) for j in range(i)]
    lines += [a-h+v for v in e]
    require(len(lines) == 27 and all(pair(u, u) == -1 for u in lines))
    require(all(pair(u, a) == 1 for u in lines))
    for fixed in lines:
        neighbours = [v for v in lines if pair(fixed, v) == 1]
        others = [v for v in lines if pair(fixed, v) == 0]
        pairs = [(u, v) for i, u in enumerate(neighbours)
                 for v in neighbours[:i] if u+v+fixed == a]
        require(len(others) == 16 and len(pairs) == 5)
        choices = set()
        for m in others:
            word = tuple(int(pair(u, m)) for u, v in pairs)
            require(all(pair(u, m)+pair(v, m) == 1 for u, v in pairs))
            transversals = [u for u in neighbours if pair(u, m) == 1]
            require(len(transversals) == 5)
            require(sum(transversals, sp.zeros(7, 1)) == 3*a-2*m-2*fixed)
            choices.add(word)
        opposite = {tuple(1-b for b in word) for word in choices}
        require(not opposite & choices)
        require(choices | opposite == set(product((0, 1), repeat=5)))
    return len(others), len(pairs), len(choices | opposite)


def wedge_test():
    """Pluecker span, the missing alternating form and the bracket."""
    e = sp.eye(4)

    def wedge(u, v):
        return sp.Matrix([u[i]*v[j]-u[j]*v[i] for i in range(4)
                          for j in range(i+1, 4)])

    span = sp.Matrix.hstack(*(wedge(e.col(i), e.col(j))
                              for i in range(2) for j in range(4)))
    require(span.rank() == 5 and span.row(5).is_zero_matrix)
    s, t, a, b = sp.symbols("s t a b")
    row = sp.Matrix([[s*s, 2*s*t, t*t]])
    u, v = sp.Matrix([-a, -b/2, 0]), sp.Matrix([0, -a/2, -b])
    require(sp.expand((row*u)[0]+s*(a*s+b*t)) == 0)
    require(sp.expand((row*v)[0]+t*(a*s+b*t)) == 0)
    require(sp.expand((row*(t*u-s*v))[0]) == 0)
    require((t*u-s*v)[0] == -a*t and (t*u-s*v)[2] == b*s)
    return span.rank()


def constants():
    q, g2 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    gram = sp.Matrix([[528, 132], [132, 108]])
    beta = g2-q/4
    sig = q/12+2*beta/15
    require((beta.T*gram*q)[0] == 0 and (beta.T*gram*beta)[0] == 75)
    require((sig.T*gram*sig)[0] == 5 and (sig.T*gram*g2)[0] == 21)
    m, h = sp.symbols("m h")
    transfer = sp.Matrix.hstack(m*q, h*beta)*sp.Matrix.hstack(q, beta).inv()
    b = sp.expand((sig.T*gram*transfer*sig)[0])
    c = sp.expand((g2.T*gram*transfer*g2)[0])
    require(b == (11*m+4*h)/3 and c == 33*m+75*h)
    require(b.subs({m: 4, h: 31}) == 56)
    k, j, l = sp.symbols("k j l")
    u = k+3*l
    n = -6+18*j
    correction = (12*7*k*k+60*u*k)*n+39*k*k*n*n/2
    diff = sp.Poly(correction+36*(u*k-k*k), j, k, l)
    require(all(a % 81 == 0 for a in diff.coeffs()))
    return b, c


def small_degrees():
    """Necessary data at seven for b at most 83. No geometric realisation."""
    data = []
    for k in (-1, 1):
        m = 7*k*k
        for h in range(m+1, (3*83-11*m)//4+1):
            if (h-m) % 3:
                continue
            b = (11*m+4*h)//3
            c = 33*m+75*h
            for u in range(isqrt(m)+1, isqrt(c*c//(108**2*m))+1):
                if (u-k) % 3 or c > 108*u*u or (c-36*(u*k-k*k)) % 81:
                    continue
                data.append((b, k, u, h, c))
    require(data == [(83, -1, 11, 43, 3456), (83, 1, 7, 43, 3456)])
    return data


def partitions(total):
    """Numbers of terms 4,9,16,25,36 in total, when total <= 38."""
    sizes = [i*i for i in range(2, 7)]
    return [v for v in product(*(range(total//x+1) for x in sizes))
            if sum(x*c for x, c in zip(sizes, v)) == total]


def centres():
    """Filter the tuples from the congruence by the exceptional terms."""
    survivors = []
    possibles = []
    for b, k, u, h, c in small_degrees():
        m = 7*k*k
        n, remainder = divmod(u*u-m, 3)
        require(not remainder and 0 < n < 60 and m == 7)
        l, remainder = divmod(3*u*u+2*m-5*h, 27)
        require(not remainder)
        # 60 | 7 n_j for all centres of weight 1 forces N_1 = 0.
        for counts in partitions(n):
            lower = [-(2*i//9) for i in counts]
            budget = l-sum(i*i*t for i, t in enumerate(lower, 2))
            if budget < 0:
                continue
            # Any term of weight >= 7 would cost at least 49.
            require(budget < 49)
            limits = [range(budget//(i*i)+1) for i in range(2, 7)]
            for extra in product(*limits):
                first = budget-sum(i*i*t for i, t in enumerate(extra, 2))
                if first >= 0:
                    possibles.append(first)
                    survivors.append((b, k, u, h, c))
    require(partitions(14) == [])
    require(partitions(38) == [(1, 1, 0, 1, 0), (1, 2, 1, 0, 0),
                               (5, 2, 0, 0, 0)])
    require(set(survivors) == {(83, -1, 11, 43, 3456)})
    require(set(possibles) == {1, 2, 6, 10})
    return survivors[0], sorted(set(possibles))


if __name__ == "__main__":
    print("Sextic ranks modulo 101", variation())
    print("Skew lines, pairs and choices for every marked line", surface())
    print("Rank of the span and bracket test", wedge_test())
    print("Second degree and fourth moment", constants())
    print("Data before the centre test for b at most 83", small_degrees())
    print("Sums for 14 and 38", partitions(14), partitions(38))
    print("Remaining data and necessary choices for L_1", centres())
