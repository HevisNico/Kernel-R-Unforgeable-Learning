#!/usr/bin/env python3
"""Finite checks for the moment tables. Python 3.10+, standard library."""
from itertools import product
from math import gcd


def require(test, *args):
    if not test:
        raise ArithmeticError(args)


def rank(rows, p):
    pivots = {}
    for row in rows:
        a = list(row)
        for k, x in enumerate(a):
            if x % p == 0:
                continue
            if k not in pivots:
                inv = pow(x, -1, p)
                pivots[k] = [v*inv % p for v in a]
                break
            a[:] = [(v-x*w) % p for v, w in zip(a, pivots[k])]
    return len(pivots)


def maps(source, target, p):
    for entries in product(range(p), repeat=source*target):
        im = [entries[i:i+target] for i in range(0, len(entries), target)]
        yield im, rank(im, p)


def shift(v, i, n):
    return [0]*i + list(v) + [0]*(n-1-i)


def projections(A, B, p):
    n, m = len(B), len(A)
    left = [shift(A[j], i, n) for i in range(n) for j in range(m)]
    right = [shift(B[i], j, m) for i in range(n) for j in range(m)]
    joint = rank([x+y for x, y in zip(left, right)], p)
    return joint-rank(right, p), joint-rank(left, p)


def image(rows, n, p):
    # Enumerate tables directly. Intersections determine the two projections.
    size = n+len(rows[0])-1
    vs = set()
    for alpha in product(range(p),repeat=size):
        vs.add(tuple(tuple(sum(x*alpha[k+i] for k,x in enumerate(row))%p for row in rows) for i in range(n)))
    return vs


def exhaustive(n, m, u, v, p):
    count = 0
    best, joint_best = n+m, n+m
    right = [(Q, s, {tuple(zip(*t)) for t in image(Q, m, p)})
             for Q, s in maps(n, v, p)]
    for P, r in maps(m, u, p):
        first = image(P, n, p)
        for Q, s, second in right:
            if not (r or s):
                continue
            a, b = projections(P, Q, p)
            common = len(first & second)
            require(len(first) == p**a * common and len(second) == p**b * common, P, Q)
            require(not r or a >= n-1+r-s, r, s, a)
            require(not s or b >= m-1+s-r, r, s, b)
            if r and s:
                joint_best = min(joint_best, a+b)
            best = min(best, max(a, b))
            count += 1
    require(count == p**(m*u+n*v)-1, count)
    require(best == min(n, m)-(n == m), best)
    require(joint_best == n+m-2, joint_best)
    print(" ", p, n, m, u, v, "|", count, "|", best, "|", joint_best)
    return count


def prefixes():
    count = 0
    for p in (2, 3, 5):
        for n in range(2, 9):
            for m in range(2, 9):
                for r in range(1, min(n, m)):
                    P = [[int(a == b) for b in range(r)] for a in range(m)]
                    Q = [[-int(a == b) for b in range(r)] for a in range(n)]
                    require(projections(P, Q, p) == (n-1, m-1), n, m, r)
                    if n == m:
                        rows = [[x+y for x, y in zip(shift(P[j], i, n), shift(Q[i], j, m))]
                                for i in range(n) for j in range(m)]
                        require(rank(rows, p) == n-1, n, r)
                    count += 1
        # Both maps injective, so the positive lower bound can disappear.
        I = [[int(a == b) for b in range(4)] for a in range(4)]
        require(projections(I, I, p) == (0, 0), p)
    print("Equal-rank constructions", count)


def many():
    # Build all coefficient rows for the examples of page 6.
    count = 0
    for q in range(3, 7):
        for n in range(2, 9):
            dims = [n]+[2]*(q-1)
            rows = []
            for x in product(*(range(d) for d in dims)):
                row = [int(x[0] == k and not any(x[1:])) for k in range(n)]
                for j in range(1, q):
                    live = x[0] == (j-1) % n and not any(x[1:j]+x[j+1:])
                    row.extend(int(live and x[j] == b) for b in range(2))
                rows.append(row)
            for p in (2, 3, 5):
                c = rank(rows, p)-rank([r[n:] for r in rows], p)
                require(c == max(n-q+1, 0), q, n, c)
                count += 1
    print("Many-table constructions", count)


def orbit_tests():
    answers = {}
    for d in range(3, 101):
        units = [k for k in range(1, d) if gcd(k, d) == 1]
        height = {i: max(min(k*i % d, d-k*i % d)-1 for k in units)
                  for i in range(1, d)}
        b = min(height.values())
        require((b == 0) == (d in (3, 4, 6)), d, b)
        if len(units) == d-1:
            require(2*b == d-3, d)
        for i in range(1, d):
            for j in range(1, d):
                if i+j == d:
                    require(max(i, j)-1 >= b, d, i, j)
                    continue
                require(any((k*i % d)+(k*j % d) > d and
                            min(k*i % d, d-k*i % d)-1 == height[i]
                            for k in units), d, i, j)
        if d in (5, 7, 11, 12, 17, 35, 41):
            answers[d] = b
    print("Unit orbits through 100", answers)


if __name__ == "__main__":
    print("  p n m u v | pairs | min max | min active sum")
    total = sum(exhaustive(*t) for t in ((2,2,1,1,3), (2,3,2,1,2),
                (3,3,2,2,2), (2,4,3,1,2)))
    print("Exhaustive nonzero pairs", total)
    prefixes()
    many()
    orbit_tests()
