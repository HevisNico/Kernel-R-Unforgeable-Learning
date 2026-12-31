"""Finite calculations for the rank, the slopes and the order test.

>>> short()
(8, 4, 11, 4, 8, 5)
>>> slopes()
(27, 1701, 1890)
>>> cycle()
(7812, -616, 2464)
>>> order(1701)[0]
(224, 11475, 1680)
"""

from fractions import Fraction as Q
from itertools import accumulate, product
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def moments(steps, d):
    ranks = tuple(accumulate(steps))
    require(min(ranks) >= d and ranks[0] == 2*d and ranks[-1] == d+1)
    for p in range(1, d+1):
        require(sum(c*j**p for j, c in enumerate(steps)) == 0)
    return sum(c*j**(d+1) for j, c in enumerate(steps))


def short():
    changes = {0: 8, 1: -4, 10: 7, 12: -7, 21: 4, 22: -3}
    steps = [changes.get(j, 0) for j in range(23)]
    require(moments(steps, 4) != 0)
    ranks = tuple(accumulate(changes.values()))
    require(-sum(j*c for j, c in changes.items() if j <= 12) == 18)
    return ranks


def digits(d):
    def indicator(t):
        total = 0
        for _ in range(d):
            t, u = divmod(t, d)
            total += u
        return int(total % d == 0)

    ranks = [0]+[d+d*indicator(j) for j in range(d**d)]+[d+1]
    steps = [b-a for a, b in zip(ranks, ranks[1:])]
    next_moment = moments(steps, d)
    return sum(c != 0 for c in steps), next_moment == 0


def partitions(n, top):
    if n == 0:
        yield ()
    for i in range(min(n, top), 0, -1):
        for rest in partitions(n-i, i):
            yield (3*i,)+rest


def slopes():
    v = 6*21**2
    require(1+(6*21*15+3*v)//2 == 4915)
    vol = Q(v, 24)
    require(vol*Q(63, 6)**2/vol**2 == 1)
    require(Q(1, 2)*Q(2, 21)*Q(1, 4) == Q(1, 84))
    p = next(z for z in range(0, 40, 3) if z**4 >= 7*(84*3)**2)
    require(p == 27 and p**4 < 7*(84*6)**2)
    possible = []
    for pos, neg in product(partitions(p//3, p//3), repeat=2):
        energy = sum(x*x for x in pos+neg)
        if energy**2 >= 7*(168*3)**2:
            possible.append((pos, neg))
    require(possible == [((27,), (27,))])
    require((Q(3, 2)*p*p)**2 < 7*(168*3)**2)
    return p, 63*p, 63*(p+3)


def minor_check():
    """Exterior algebra with holomorphic indices 0..3, conjugates 4..7."""
    def wedge(a, b):
        out = {}
        for u, x in a.items():
            for v, y in b.items():
                if set(u).isdisjoint(v):
                    w = tuple(sorted(u+v))
                    sign = (-1)**sum(i > j for i in u for j in v)
                    out[w] = out.get(w, 0)+sign*x*y
        return out

    def top(*forms):
        result = {(): 1}
        for form in forms:
            result = wedge(result, form)
        return result.get(tuple(range(8)), 0)

    # Strip the common imaginary unit from all (1,1) forms.
    w1, w2 = {(0, 4): 1, (1, 5): 1}, {(2, 6): 1, (3, 7): 1}
    require(top(w1, w1, w2, w2) == 4)
    for b, c, d, e in product((-1, 0, 2), repeat=4):
        rows = ((1, 2, b, c), (2, 3, d, e), (b, d, -2, 1), (c, e, 1, 5))
        a = {(i, j+4): rows[i][j] for i, j in product(range(4), repeat=2)}
        require(top(a, a, w1, w2) == 2*(4*3-b*b-c*c-d*d-e*e))
        require(abs(top(a, a, {(0, 1): 1}, {(6, 7): 1})) == 2*abs(b*e-c*d))
    return 3**4


def order(m):
    """Return equation counts and the exponent N. Never construct 3**N."""
    require(isinstance(m, int) and m > 0)

    def r(t):
        return ((21*t*t-15*t)//2+6)**2

    v = 6*21**2
    ell = m//v+1
    a, b = ell+5, 0
    require(ell*v > m and 9828-(a-1)*v < -m)
    for j in range(1, 5):
        euler = sum((-1)**i*comb(4-j, i)*r(-i) for i in range(5-j))
        u = 5*v*comb(ell+j-1, j)+5*abs(euler)+2*b
        if j > 1:
            a += u
        if j < 4:
            b = a*(u+b)

    p = comb(6, 2)
    n = p*p-1
    quadrics = comb(p, 2)**2+2*p*comb(6, 4)
    cubics = 2*p*comb(6+3-1, 3)
    t = 5*v*comb(n+ell+3, 4)+u+b
    w = (n+1)*2**(n+1)*t
    size = 21+(1+quadrics+cubics)*comb(2*n+3, n)*w*w
    return (n, quadrics, cubics), size


def cycle():
    row = (0, 15*21, 2*21**2, 15*21, 0)
    degree = sum(comb(4, i)*c for i, c in enumerate(row))
    r, n = -4*22*7, 16*22*7
    require(r*r == 154*n and degree == 7812)
    return degree, r, n


if __name__ == "__main__":
    print("Ranks at the six indices", short())
    print("Nonzero changes and extra cancellation in dimensions 2 through 6", [digits(d) for d in range(2, 7)])
    print("Exterior products checked", minor_check())
    print("Minimum p allowed by (6) and the two cutoffs", slopes())
    counts, size = order(1701)
    print("Ambient dimension, quadrics and cubics", counts)
    print("Number of decimal digits of N(1701)", len(str(size)))
    print("Unit degree coefficient and the two contractions", cycle())
