"""Find certificates with exact rational arithmetic. Only used for discovery."""
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def shortest(t, d, cost):
    """Cheapest positive-length return to 0 with integer-scaled costs."""
    check(all(x > 0 for x in cost), cost)
    mult = lcm(*(x.denominator for x in cost))
    w = tuple(int(mult*x) for x in cost)
    start = (0,)*5
    best = {0: (0, start)}
    ans = None
    for _ in range(d):
        more = {}
        for r, (price, counts) in best.items():
            for i, x in enumerate(t):
                rem, z = (r+x) % d, price+w[i]
                if ans is not None and z >= ans[0]:
                    continue
                if rem and rem in more and z >= more[rem][0]:
                    continue
                u = counts[:i] + (counts[i]+1,) + counts[i+1:]
                if rem:
                    more[rem] = (z, u)
                else:
                    ans = (z, u)
        best = more
        if not best:
            break
    return Q(ans[0], mult), ans[1]


@lru_cache(None)
def solve(t, d):
    """Exact column generation. Return either a packing or a price vector."""
    eye = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    # Slacks have indices 0 to 4. The next six columns give initial bounds.
    columns = eye + [tuple(d*x for x in row) for row in eye] + [(1,)*5]
    basis = list(range(5))
    inv = [[Q(x) for x in row] for row in eye]
    while True:
        basic = [sum(row) for row in inv]
        check(min(basic) >= 0, basis)
        dual = tuple(sum((inv[i][j] for i, b in enumerate(basis) if b >= 5), Q(0))
                     for j in range(5))
        if sum(dual) > 1:
            scale = lcm(*(x.denominator for x in basic))
            cert = tuple((int(scale*x), columns[b]) for x, b in zip(basic, basis)
                         if b >= 5 and x > 0 and min(columns[b]) == 0)
            return cert, None
        enter = next((i for i, u in enumerate(columns) if dot(dual, u) < int(i >= 5)), None)
        if enter is None:
            check(sum(dual) == 1 and min(dual) > 0, dual)
            price, u = shortest(t, d, dual)
            if price >= 1:
                scale = lcm(*(x.denominator for x in dual))
                return None, tuple(int(x*scale) for x in dual)
            check(u not in columns and min(u) == 0, u)
            enter = len(columns)
            columns.append(u)
        h = [dot(row, columns[enter]) for row in inv]
        _, _, pivot = min((basic[i]/h[i], basis[i], i) for i in range(5) if h[i] > 0)
        row = [x/h[pivot] for x in inv[pivot]]
        for i in range(5):
            if i != pivot:
                inv[i] = [x-h[i]*y for x, y in zip(inv[i], row)]
        inv[pivot] = row
        basis[pivot] = enter
