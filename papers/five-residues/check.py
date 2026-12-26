#!/usr/bin/env python3
"""How far can five residues move? Python 3.10+, standard library.

Run with --details to print every packing and price certificate.
All results returned by search.py are checked here using integers.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations_with_replacement as multisets
from math import gcd, lcm
import argparse

from search import solve


def require(test, *args):
    if not test:
        raise ArithmeticError(args)


@lru_cache(None)
def units(d):
    return tuple(i for i in range(1, d) if gcd(i, d) == 1)


def profile(t, d):
    return tuple(sum(k*x % d for x in t) for k in units(d))


def orbits(d):
    # Some unit gives sum 2d. Fix that orientation before sorting.
    out = set()
    for a in multisets(range(1, d), 4):
        z = 2*d - sum(a)
        if not a[-1] <= z < d:
            continue
        t = a + (z,)
        if any(d-x in t[j+1:] for j, x in enumerate(t)):
            continue
        if set(profile(t, d)) == {2*d, 3*d}:
            out.add(min(tuple(sorted(k*x % d for x in t)) for k in units(d)))
    return sorted(out)


def fibre(t, d, D):
    """Match two entries against three by packing the coordinates into digits."""
    require(D % d == 0, d, D)
    lifted = tuple(x*(D//d) for x in t)
    target = profile(lifted, D)
    weights = [0]*D
    # The base exceeds any sum of five digits. Half the units suffice.
    for k in units(D):
        if 2*k < D:
            for x in range(1, D):
                weights[x] = 5*D*weights[x] + k*x % D
    pairs = defaultdict(list)
    for x, y in multisets(range(1, D), 2):
        pairs[weights[x]+weights[y]].append((x, y))
    total = sum(lifted)
    code = sum(weights[x] for x in lifted)
    for i in range(1, total//5+1):
        for j in range(i, (total-i)//4+1):
            want = code-weights[i]-weights[j]
            for k in range(j, min(D, (total-i-j)//3+1)):
                for r, s in pairs.get(want-weights[k], ()):
                    if k <= r:
                        v = (i, j, k, r, s)
                        require(profile(v, D) == target, v, t)
                        yield v


def packing(t, d, witness):
    used = [0]*5
    count = 0
    for m, u in witness:
        require(type(m) is int and m > 0 and len(u) == 5, m, u)
        require(all(type(x) is int and x >= 0 for x in u) and any(u), u)
        require(sum(x*y for x, y in zip(t, u)) % d == 0, t, u)
        count += m
        used = [x+m*y for x, y in zip(used, u)]
    require(count > max(used), used, count)
    return max(used), count


def prices(t, d, w):
    # Dijkstra from the first step, with 0 as target. A word can reuse a slot.
    require(len(w) == 5 and all(type(x) is int and x > 0 for x in w), w)
    todo = []
    for x, cost in zip(t, w):
        heappush(todo, (cost, x))
    visited = set()
    while todo:
        cost, a = heappop(todo)
        if a in visited:
            continue
        if not a:
            require(cost == sum(w), t, d, w, cost)
            return
        visited.add(a)
        for x, step in zip(t, w):
            if (a+x) % d not in visited:
                heappush(todo, (cost+step, (a+x) % d))
    raise ArithmeticError(t)


@lru_cache(None)
def gain(t, d):
    yes, no = solve(t, d)
    require((yes is None) != (no is None), t)
    if yes:
        packing(t, d, yes)
        return True
    prices(t, d, no)
    return False


# Values are (denominator, weights in increasing order of units below D/2,
# expected fibre size at lcm(6,d)). The inputs on these three lines use D=2d.
A = (1, 2, 15, 23, 29)
B = (1, 19, 26, 29, 30)
C = (1, 10, 16, 18, 37)
SCORES = {
    (35, A): (140, (-1,-3,3,-3,1,-1,-1,-1,1,-1,1,1), 12),
    (35, B): (140, (1,-1,1,-3,-1,-3,-1,-1,-1,1,1,3), 12),
    (41, C): (902, (-12,4,-11,-6,-11,2,1,14,-9,-5,0,3,-7,15,3,-6,11,12,2,-22), 11),
}


def score(D, t, den, weights):
    keys = [k for k in units(D) if 2*k < D]
    require(len(keys) == len(weights), keys, weights)

    def evaluate(x):
        return sum(w*(k*x % D - D//2) for k, w in zip(keys, weights))

    require(max(abs(evaluate(x)) for x in range(1, D)) <= den, D)
    return tuple(evaluate(x) for x in t)


def no_gain(d, t, details):
    den, weights, expected = SCORES[d, t]
    a = score(2*d, tuple(2*x for x in t), den, weights)
    require(sum(a) > 4*den, t, a)
    D = lcm(d, 6)
    vs = list(fibre(t, d, D))
    require(len(set(vs)) == len(vs) == expected, t, len(vs))
    counts = Counter(lcm(*(D//gcd(x, D) for x in v)) for v in vs)
    distribution = {35: 2, 70: 4, 105: 3, 210: 3} if d == 35 else {41: 1, 82: 10}
    require(counts == distribution, counts)
    for v in vs:
        require(not gain(v, D), v)
        if details:
            print("  prices", D, v, solve(v, D)[1])
    print("  obstruction", d, t, "scores", a, "/", den, "fibre", D, len(vs))


def examples():
    # Sharpness of the strict score condition.
    require(sum(score(10, (1, 4, 5), 10, (-1, -3))) == 20)
    require(profile((2, 8, 10), 20) == profile((1, 8, 11), 20))
    require(30 % 20 != 0)
    prices((1,1,14,17,19), 26, (1,1,1,4,6))
    packing((3,5,14,15,29), 33, ((33,(0,1,2,0,0)), (33,(1,0,0,2,0)), (2,(0,0,0,0,33))))
    t = (1, 1, 14, 17, 19)
    v = (1, 2, 13, 17, 19)
    require(profile(t, 26) == profile(v, 26) and not gain(t, 26))
    w = ((3,(0,1,0,0,4)), (6,(0,0,2,0,0)), (4,(1,0,0,3,0)))
    require(packing(v, 26, w) == (12, 13))
    # Verify a short identity in the larger modulus, including cancellations.
    t, v = (1,13,15,15,22), (3,5,14,15,29)
    blocks = [(2,24,46,60), (7,38,43,44), (8,30,42,52),
              (14,26,33,59), (20,23,33,56), (30,36)]
    for b in blocks:
        require(set(profile(b, 66)) == {33*len(b)}, b)
    rest = list(sum(blocks, ()))
    for i in (7, 14, 20, 23, 24, 33):
        rest.remove(i)
        rest.remove(66-i)
    require(sorted(rest) == sorted([2*x for x in t]+[66-2*x for x in v]))
    require(profile(t, 33) == profile(v, 33) and gain(v, 33))


def classify(t, d):
    if gain(t, d):
        return 0, d, t
    for D in (d, 2*d):
        for v in fibre(t, d, D):
            if gain(v, D):
                return 1+(D != d), D, v
    require((d, t) in SCORES, d, t)
    return 3, None, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    examples()
    print("d   orbits   direct  same d   twice  excluded")
    totals = [0]*4
    failed = []
    for d in [*range(6, 38), 41]:
        ts = orbits(d)
        row = [0]*4
        for t in ts:
            label, D, v = classify(t, d)
            row[label] += 1
            if label == 3:
                failed.append((d, t))
            else:
                require(profile(tuple(x*(D//d) for x in t), D) == profile(v, D))
                if args.details:
                    print("  packing", d, t, "via", D, v, solve(v, D)[0])
        print(f"{d:2}{len(ts):8}"+"".join(f"{n:8}" for n in row), flush=True)
        totals = [x+y for x, y in zip(totals, row)]
        if d == 34:
            require(totals == [1401, 495, 0, 0], totals)
    require(totals == [1954, 678, 3, 3] and set(failed) == set(SCORES), totals)
    print("Total", sum(totals), *totals)
    for d, t in failed:
        no_gain(d, t, args.details)


if __name__ == "__main__":
    main()
