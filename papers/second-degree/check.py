"""Exact checks for the second degree.

>>> restrictions()
(29, 29, 36, 34, 34)
>>> bounds(7)
(90, 60, 17, 19)
>>> at_seven()[-2:]
[(131, -1, 17, 79, 6156), (131, 1, 19, 79, 6156)]
>>> equality()
[(16, 6, 0), (7, 10, 0), (3, 10, 1)]
"""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod

import sympy as sp


def require(test):
    if not test:
        raise ArithmeticError("check failed")


def restrictions():
    """Triple products of the coordinates on pages 15, 16 and 21."""
    x, y, t = sp.symbols("x y t")
    cases = [[x, x*t**2+y*t**3, y, y*t**2, y*t**4],
             [x, x*t+y, y*t**3, y*t**4, y*t**5],
             [x, y, x*t**2, y*t**2, x*t**3, y*t**3],
             [x, y, x*t**2, y*t**2, y*t**3, y*t**4],
             [x, x*t+y, y*t**2, y*t**3, y*t**4, y*t**5]]
    ranks = []
    for coordinates in cases:
        columns = [sp.Poly(prod(v), x, y, t).as_dict()
                   for v in combinations_with_replacement(coordinates, 3)]
        rows = sorted(set().union(*(set(d) for d in columns)))
        a = sp.Matrix([[col.get(i, 0) for col in columns] for i in rows])
        mod = sp.polys.matrices.DomainMatrix.from_Matrix(a).convert_to(sp.GF(101))
        require(a.cols == (35 if len(coordinates) == 5 else 56) and mod.rank() == a.rank())
        ranks.append(a.rank())
    require(ranks == [29, 29, 36, 34, 34])
    return tuple(ranks)


def classes():
    """Each column is in the basis Sigma, c."""
    u, m, h = sp.symbols("u m h")
    g2, c = sp.Matrix([3, 1]), sp.Matrix([0, 1])
    g2_image = m*g2+5*(h-m)*c/3
    first = u**2*g2-g2_image
    second = 5*g2_image-8*h*c-(5*g2-8*c)
    require(sp.expand(first[1]-(3*u**2+2*m-5*h)/3) == 0)
    require(sp.expand(second[1]-(h-10*m+9)/3) == 0)
    require(sp.expand(first[0]-3*(u**2-m)) == 0)
    require(sp.expand(second[0]-15*(m-1)) == 0)
    return sp.factor(first[0]/9), sp.factor(second[0])


def tree(parents, nu):
    """Proximity in order of creation. Each row gives the earlier curves."""
    n = len(parents)
    proximity = sp.eye(n)
    for j, earlier in enumerate(parents):
        for i in earlier:
            require(i < j)
            proximity[i, j] = -1
    # In the total basis the intersection matrix is minus the identity.
    paths = proximity.inv()
    a = paths.T*sp.ones(n, 1)
    mu = paths*sp.Matrix(nu)
    require(sum(a[i]*nu[i] for i in range(n)) == sum(mu))
    require(proximity.T*a == sp.ones(n, 1))
    gram = -proximity*proximity.T

    def pairing(v, w):
        return (v.T*gram*w)[0]

    def chi(v):
        return -(pairing(v, v)+pairing(v, a))/2

    require(chi(a) == n)
    for b in product(*(range(int(x)//2+1) for x in a)):
        j = sp.Matrix(b)
        h = a-j
        w = proximity.T*j
        require(pairing(j, h) == sum(x*(x-1) for x in w))
        cost = 0
        used = sp.zeros(n, 1)
        for k, count in [(2, j), (1, h-j)]:
            for i, times in enumerate(count):
                e = sp.eye(n).col(i)
                for _ in range(times):
                    cost += k*(1-pairing(e, used))
                    used += e
        require(cost == chi(j)+chi(h) == n+pairing(j, h))
        require(cost >= n)
    return tuple(a), tuple(mu)


def trees():
    result = tree([(), (0,), (0, 1)], (0, 0, 2))
    require(result == ((1, 2, 4), (4, 2, 2)))
    require(tree([(), (0,), (1,)], (0, 0, 3)) == ((1, 2, 3), (3, 3, 3)))
    require(tree([(), (0,), (0,)], (0, 2, 3)) == ((1, 2, 2), (5, 2, 3)))
    return result


def ceil_sqrt(n):
    k = isqrt(n)
    return k if k*k == n else k+1


def bounds(m):
    """Return D, L and the lower bounds from Theorem 2 and Corollary 14."""
    d, ell = 15*(m-1), 60//gcd(60, m)
    need = 16*m-15
    if d < 3*ell:
        need = max(need, m+3*min(d, 2*ell))
    before = ceil_sqrt(need)
    if d < 3*ell:
        need = max(need, m+3*min((9*d+6)//7, 2*ell))
    return d, ell, before, ceil_sqrt(need)


def at_seven():
    data = []
    for h in range(8, 80):
        if (h-7) % 3:
            continue
        b, c = (77+4*h)//3, 231+75*h
        for sign in (-1, 1):
            for u in range(1, isqrt(c*c//(7*108**2))+1):
                if c > 108*u*u or (u-sign) % 3:
                    continue
                if (c-36*(u*sign-1)) % 81:
                    continue
                data.append((b, sign, u, h, c))
    require(len(data) == 12)
    require(sorted({r[0] for r in data}) == [83, 95, 107, 119, 131])
    after = [r for r in data if r[2] >= bounds(7)[2]]
    require(after == [(131, -1, 17, 79, 6156), (131, 1, 19, 79, 6156)])
    require([r for r in after if r[2] >= bounds(7)[3]] == [(131, 1, 19, 79, 6156)])
    return sorted(data, key=lambda x: (x[0], x[2]))


def counts(w, reduced=False):
    """Enumerate all weighted sums, using the bounds of pages 25 and 26."""
    def capacity(j):
        if j in (2, 3):
            return {2: 3, 3: 6 if reduced else 7}[j]
        return Fraction(18*j, 5)-3

    def search(left, j, total, row):
        if not left:
            if total >= 90:
                yield row, total
            return
        if j*j > left:
            return
        for n in range(left//(j*j)+1):
            yield from search(left-n*j*j, j+1, total+n*capacity(j), row+(n,))

    return list(search(w, 2, 0, ()))


def equality():
    require([(u*u-7)//3 for u in (17, 19)] == [94, 118])
    a, b = counts(94), counts(118)
    require(not a)
    result = []
    for row, total in b:
        require(total >= 90 and not any(row[3:]))
        result.append((row+(0,))[:3])
    result.sort(reverse=True)
    require(result == [(16, 6, 0), (7, 10, 0), (3, 10, 1)])
    require(not counts(94, True) and not counts(118, True))
    return result


def quadrics():
    """Parameters in pages 22 to 24 for each rank, including the hyperplane."""
    def forms(rank):
        return rank*(5-rank) + rank*(rank+1)//2 - 1

    smooth = 5+forms(5)+3+8
    point = 5+forms(4)+7+8-3
    line = max(5+forms(3)+5+(2*a+1)+(2-a)+7-3 for a in (1, 2))
    dimensions = (smooth, point, line)
    require(dimensions == (30, 30, 30))
    require(max(dimensions)-(35-5-1) == 1)
    return dimensions


def jets():
    """Lengths of the interpolation schemes of Corollary 16."""
    cases = []
    for k in range(1, 5):
        for w in combinations_with_replacement(range(1, 5), k):
            if sum(w) != 4:
                continue
            length = sum(t+1 for t in w)
            require(length+2 <= 10)
            require(all(length+t+1 <= 10 for t in w))
            cases.append(w)
    require(len(cases) == 5)
    return cases


if __name__ == "__main__":
    print("Cubic ranks over Q and modulo 101", restrictions())
    print("Coefficients W and D", classes())
    print("Third blow-up at an intersection, a and mu", trees())
    require(bounds(1)[2] == 1 and bounds(4)[2] == 7)
    print("D, L and bounds on u for m = 1, 4, 7",
          [bounds(i) for i in (1, 4, 7)])
    print("Candidates from (16) with b at most 131")
    for row in at_seven():
        print(*row)
    print("After Theorem 2", [r for r in at_seven() if r[2] >= bounds(7)[2]])
    print("Quadric counts for ranks 5, 4 and 3", quadrics())
    print("After Corollary 14", [r for r in at_seven() if r[2] >= bounds(7)[3]])
    print("Weighted counts for 2, 3, 4 at u = 19", equality())
    print("Possible zero multiplicities before geometric tests", jets())
