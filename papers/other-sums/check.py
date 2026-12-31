"""Finite checks for Can another cycle carry the same trace?

>>> flat, cubes = contacts()
>>> flat[0] == flat[1] == (0, 4, 4, 4, 8, 8, 12, 16)
True
>>> cubes
(16, 25, 25, 28, 37, 38)
>>> order(cubes)
59
>>> bounds()
(100, -80, 10)
>>> squares()
(-21, -245, -3, -1)
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement as cwr
from itertools import product
from fractions import Fraction as Q
from math import comb

from joins import P, profile, rank


B, C = range(4), range(4, 8)
POWERS = 7


def convolve(x, y):
    return tuple(sum(x[i]*y[k-i] for i in range(k+1)) % P
                 for k in range(min(len(x), len(y))))


def reduction():
    """Square-free middle words in the two blocks after pole reduction."""
    first, second = rank.arc()
    blocks = rank.block(first, -1), rank.block(second, 1)

    @lru_cache(None)
    def words(word):
        x, y = [fn(tuple(word.count(i) for i in basis))
                for fn, basis in zip(blocks, (B, C))]
        out = defaultdict(lambda: [0]*(POWERS+1))
        for (i, a), s in x.items():
            for (j, b), t in y.items():
                if i+j <= POWERS and sum(a)+sum(b) == 4:
                    out[a+b][i+j] += s*t
        return {key: tuple(z % P for z in val) for key, val in out.items()}

    @lru_cache(None)
    def quartic(word):
        values = [0]*(POWERS+1)
        for key, vec in words(word).items():
            if all(key[i]+key[i+4] == 1 for i in B):
                weight = 1 if key[0] else rank.RHO
                for i, t in enumerate(vec):
                    values[i] += weight*t
        return tuple(v % P for v in values)

    return words, lambda *indices: quartic(tuple(sorted(indices)))


def constraints(words, block):
    """Four linear numerators per order against 17 central quartics."""
    keys = [w for w in product((0, 1), repeat=8)
            if sum(w) == 4 and sum(w[:4]) % 3 == int(block == B)]
    rank.require(len(keys) == 17)
    rows, ranks = [], []
    for k in range(POWERS+1):
        for v in block:
            terms = words((v,))
            rows.append([terms.get(key, (0,)*(POWERS+1))[k] for key in keys])
        ranks.append(rank.rank([row[:] for row in rows]))
    return tuple(ranks)


def change(lam):
    """Solve Lambda(T M a) = Lambda(T a) with T a first square-free cubic."""
    triples = list(choose(B, 3))
    omit = [next(i for i in B if i not in t) for t in triples]
    result = [[[] for _ in B] for _ in B]
    for k in range(POWERS+1):
        for h, t in enumerate(triples):
            i = omit[h]
            for j in B:
                s = lam(*t, j)[k]
                s -= sum(lam(*t, 4+a)[l]*result[a][j][k-l]
                         for a in B for l in range(1, k+1))
                result[i][j].append(s*pow(lam(*t, 4+i)[0], -1, P) % P)
    for t in triples:
        for j in B:
            lhs = [convolve(lam(*t, a+4), result[a][j]) for a in B]
            rank.require(tuple(sum(v) % P for v in zip(*lhs)) == lam(*t, j))
    return result


def cubic_maps(lam):
    """Matrices on two copies of Sym^3, rows indexed by (l,i,j)."""
    m = change(lam)
    basis = list(cwr(B, 3))
    rows = [[[0]*40 for _ in range(64)] for _ in range(6)]
    for r, (l, i, j) in enumerate(product(B, repeat=3)):
        for a, b in product(B, repeat=2):
            col = basis.index(tuple(sorted((l, a, b))))
            for k, s in enumerate(lam(a, b, i, 4+j)[:6]):
                rows[k][r][col] += s
            for u, v in product(B, repeat=2):
                terms = convolve(lam(i, 4+j, 4+u, 4+v),
                                 convolve(m[u][a], m[v][b]))
                for k, s in enumerate(terms[:6]):
                    rows[k][r][col+20] += s
    return [[[x % P for x in row] for row in mat] for mat in rows]


def contacts():
    old = rank.ORDER
    rank.ORDER = POWERS
    try:
        words, lam = reduction()
        flat = tuple(constraints(words, block) for block in (B, C))
        return flat, profile(cubic_maps(lam))
    finally:
        rank.ORDER = old


def order(pivots):
    return sum(pivots[-1]-r for r in pivots)


def squares():
    def coeff(n, k):
        return sum(comb(n, i)*(-3)**(k-i) for i in range(k+1))

    def scroll(d):
        return d*coeff(5, 3)-2*coeff(5, 2)+d*coeff(4, 2)

    plane = coeff(4, 3)
    cross = (1-plane)//2
    target = plane*(16+4+1)+2*cross*(8+4+2)
    return target, 49*plane, scroll(5), scroll(7)


def bounds():
    """Extract the coefficient of a^3 b^3 in ((x+a)(y+b)-q^2)^5."""
    coeffs = tuple((-1)**i*comb(5, i)*comb(5-i, 3)**2 for i in range(3))
    return coeffs


def volume(q):
    return 240*(10-8*q*q+q**4)


def tangent():
    """Page 21, raising the positive quantities to integer powers."""
    q = Q(1107, 1000)
    value = volume(q)
    slope = 240*q*(4-q*q)
    rank.require(0 < value < Q(4494, 1000)**4)
    rank.require(Q(8126, 1000)**4 < slope**4/value**3 < Q(8127, 1000)**4)
    rank.require(15**2*7 < Q(39687, 1000)**2)
    rank.require((4-Q(5, 4)**2)**2 < 6)
    # K^(4/3) = 3^(4/3)/2 + 8/3, using an upper bound for 3^(1/3).
    root = Q(14423, 10000)
    rank.require(root**3 > 3)
    rank.require(Q(3, 2)**4*(3*root/2+Q(8, 3))**3 < Q(4888, 1000)**4)

    def upper(x):
        return (39687*x + Q(4888, 1000)*(4494+8127*q-8126*x))/1000

    limit = max(upper(0), upper(Q(5, 4)))
    rank.require(limit < 66)
    return limit


def surface():
    """Expand the signed average using Gamma_2 = sum H_2(i) - Gamma_0 - Gamma_1."""
    same = Q(13, 2), 0, -3
    others = -8, -3, 0
    factors = [(Q(a, 27)-Q(b, 54)) for a, b in zip(same, others)]
    graphs = [-6*x for x in factors]
    rank.require([v-graphs[2] for v in graphs[:2]] == [-3, -1])
    coeff = [n*sum(factors)+graphs[2] for n in (2, 5, 2)]
    coeff[1] += Q(sum(others), 6)
    rank.require(coeff == [Q(4, 3), Q(1, 2), Q(4, 3)])
    return coeff


def ambient():
    s = surface()
    t = [Q(n, 3) for n in (-4, 7, 7, -4)]
    mid = sum(s)+sum(t)
    rank.require(mid == Q(31, 6))
    for v in (1, 2):
        result = [0]*(v+4)
        for i, j in product(range(4), range(v+1)):
            result[i+j] += t[i]
        for i, j in product(range(3), range(v)):
            result[i+j+1] += s[i]
        ends = t[:2]
        rank.require(result == ends+[mid]*v+ends[::-1])
    return mid


def limit_of_test():
    u = [1, 0, -1, Q(-1, 2), 0, Q(1, 2)]
    counts = [27]*3+[216]*3
    norm = sum(n*(1-x)**4 for n, x in zip(counts, u))
    rank.require(sum(x*w for x, w in zip(u, (Q(13, 2), 0, -3, -8, -3, 0))) == Q(27, 2))
    q = Q(9, 8)
    rank.require(volume(q) > norm*Q(2, 3)**4)
    rank.require((15*q)**2*7 > (57-Q(27, 2))**2)
    return norm


if __name__ == "__main__":
    flat, cubes = contacts()
    print("Two sets of flat constraints", flat)
    print("Cumulative pivots on the two cubic spaces", cubes)
    print("Order of a nonzero minor of size 38", order(cubes))
    print("Squares of target, repeated plane, scrolls of degree 5 and 7", squares())
    print("Coefficients of the volume polynomial", bounds())
    print("Upper bound for the tangent estimate", tangent())
    print("Middle coefficient on both products and coefficient on U", ambient())
    print("Fourth power of the dual norm on page 28", limit_of_test())
