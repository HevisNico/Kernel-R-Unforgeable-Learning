"""Finite computations for Can four graphs carry seven?

Run with Python 3.10+ and no third-party packages.

>>> graph_sums()
(22, 12, 6)
>>> bundles()
[(2, 1, 1029, 1266, 1029, 0), (3, 1, 5565, 7140, 5565, 0), (2, 2, 2190, 2205, 2085, 105)]
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb

P = 101


def check(ok):
    if not ok:
        raise ArithmeticError("verification failed")


def graph_sums():
    """Only the diagonal group remains after the monomial argument."""
    chars = [a for a in product((1, 2), repeat=6) if sum(a) % 3 == 0]
    group = [(0,) + a for a in product(range(3), repeat=5)]

    def values(g):
        return tuple(sum(i*j for i, j in zip(g, a)) % 3 for a in chars)

    tables = {g: values(g) for g in group}
    check(len(set(tables.values())) == 243)
    good = [g for g, row in tables.items()
            if all(x in (0, a[-1]) for x, a in zip(row, chars))]
    sols = {gs for gs in combinations_with_replacement(good, 4)
            if all(sum(tables[g][i] != 0 for g in gs) == 1
                   for i in range(len(chars)))}

    def normalize(g):
        return tuple((i-g[0]) % 3 for i in g)

    e = (0,)*6
    tau = (0,)*5+(1,)
    target = {(e, e, e, tau)}
    for j in range(5):
        pair = [normalize(tuple(b*int(i == j) for i in range(5))+(2,))
                for b in (1, 2)]
        target.add(tuple(sorted([e, e]+pair)))
    check(sols == target)
    # a+b*w+c*w^2 lies on the rational line 3+w.
    counts = [(a, b, c) for a, b, c in product(range(5), repeat=3)
              if 1 <= a+b+c <= 4 and a-c == 3*(b-c) and b != c]
    check(counts == [(3, 1, 0)])
    return len(chars), len(good), len(sols)


def monomials(d):
    if d >= 0:
        for indices in combinations_with_replacement(range(6), d):
            yield tuple(indices.count(i) for i in range(6))


def shift(a, i, delta):
    return a[:i]+(a[i]+delta,)+a[i+1:]


def pairs(d, m):
    for a in monomials(d):
        for b in monomials(m):
            yield a, b


class Basis:
    """Sparse column elimination with exact residue arithmetic."""
    def __init__(self):
        self.pivots = {}

    def add(self, vector):
        v = {i: x % P for i, x in vector.items() if x % P}
        while v:
            lead = max(v)
            if lead not in self.pivots:
                inv = pow(v[lead], -1, P)
                self.pivots[lead] = {i: (x*inv) % P for i, x in v.items()}
                return
            factor = v[lead]
            for i, x in self.pivots[lead].items():
                c = (v.get(i, 0)-factor*x) % P
                if c:
                    v[i] = c
                else:
                    v.pop(i, None)

    def __len__(self):
        return len(self.pivots)


def dim(d, m):
    def size(k, l):
        if k < 0 or l < 0:
            return 0
        return comb(k+5, 5)*comb(l+5, 5)
    return size(d, m)-size(d-3, m)-size(d-1, m-1)+size(d-4, m-1)


def quotient(d, m):
    """Span of the bidegree (d,m) parts of (F, sum x_i y_i)."""
    row = Basis()
    for a, b in pairs(d-3, m):
        row.add({(shift(a, i, 3), b): 1 for i in range(6)})
    for a, b in pairs(d-1, m-1):
        row.add({(shift(a, i, 1), shift(b, i, 1)): 1 for i in range(6)})
    check(comb(d+5, 5)*comb(m+5, 5)-len(row) == dim(d, m))
    return row


def contraction(d, m):
    target = quotient(d+2, m-1)
    start = len(target)
    for a, b in pairs(d, m):
        target.add({(shift(a, i, 2), shift(b, i, -1)): b[i]
                    for i in range(6) if b[i]})
    return len(target)-start


def products():
    domain = quotient(4, 2)
    start = len(domain)
    zero = (0,)*6
    for (i, j), (k, l) in combinations_with_replacement(combinations(range(6), 2), 2):
        terms = defaultdict(int)
        for a, b, s in ((i, j, 1), (j, i, -1)):
            for c, d, t in ((k, l, 1), (l, k, -1)):
                x = shift(shift(zero, a, 2), c, 2)
                y = shift(shift(zero, b, 1), d, 1)
                terms[x, y] += s*t
        domain.add(terms)
    return len(domain)-start


def bundles():
    check(all(P % i for i in range(2, 1+int(P**0.5))))
    results = []
    for m, t in [(2, 1), (3, 1), (2, 2)]:
        d = m+t
        rank = contraction(d, m)
        lower = products() if (m, t) == (2, 2) else 0
        check(rank+lower == dim(d, m))
        results.append((m, t, dim(d, m), dim(d+2, m-1), rank, lower))
    return results


def moments():
    """Solve the two Laurent coefficient equations, then centre the moments.

    Set the nonzero normal residue and the coefficient of az to one by rescaling.
    The variable is t^i / z^2. The regular parts do not contribute here.
    """
    def power(polynomial, n, order):
        result = [1] + [0]*order
        for _ in range(n):
            result = [sum(polynomial[j]*result[k-j]
                          for j in range(min(k+1, len(polynomial))))
                      for k in range(order+1)]
        return result[order]

    p = [1, 1]
    for order in (2, 3):
        value = power(p, order+1, order)
        p.append(Fraction(-value, order+1))
        check(power(p, order+1, order) == 0)
    m1, m2, m3 = [-power(p, k, k) for k in (1, 2, 3)]
    c2 = m2-Fraction(m1*m1, 3)
    c3 = m3-m1*m2+Fraction(2*m1**3, 9)
    check(p[2:] == [-1, 2] and (m1, m2, m3) == (-1, 1, -1))
    check((c2, c3) == (Fraction(2, 3), Fraction(-2, 9)))
    return tuple(map(str, (p[2], p[3], c2, c3)))


def numerical():
    # Projector on the primitive block and the square of 3 Delta + graph(tau).
    euler = sum(comb(6, i)*(-3)**(4-i) for i in range(5))*3
    fixed = sum(comb(5, i)*(-3)**(3-i) for i in range(4))*3
    check((euler, fixed) == (27, -6))
    square = 10*euler+6*fixed
    check(square-5*12**2//9 == 154 == 22*7)
    return square, square-80


if __name__ == "__main__":
    print("Characters, allowed elements, unordered graph sums:", *graph_sums())
    print("m t domain target contraction products")
    for row in bundles():
        print(*row)
    print("Leading coefficients and centred residues:", *moments())
    print("Square and residual square:", *numerical())
