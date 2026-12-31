#!/usr/bin/env python3
"""Check the component counts using exact rationals on small regular hosts.

The hyperedges are the triangles of an octahedron or of one of two
two-sheeted covers. The second test uses four free vertices in A5.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from constants import G, check, cycles, inv, mul, one


def octahedron():
    return [(i, 2+j, 4+k) for i, j, k in product(range(2), repeat=3)]


def cover(kind):
    if not kind:
        return octahedron()
    result = []
    for i, row in enumerate(octahedron()):
        for layer in (0, 1):
            result.append(tuple(v+6*(layer ^ int((i == 0 and j == 0) or
                                                 (kind == 2 and i == 3 and j == 1)))
                                for j, v in enumerate(row)))
    return result


def census(kind):
    rows = cover(kind)
    n = 3*len(rows)//4
    check(Counter(x for r in rows for x in r) == Counter({i: 4 for i in range(n)}), "degree")
    check(len(set(map(frozenset, rows))) == len(rows), "simple")
    adj = [set().union(*(set(row) for row in rows if i in row)) - {i} for i in range(n)]
    check(max(map(len, adj)) <= 8, "neighbors")
    masses = {p: [F(0)]*n for p in (F(1, 6), F(1, 3))}
    ordinary, dense = Counter(), Counter()
    for mask in range(1, 1 << n):
        s = {i for i in range(n) if mask >> i & 1}
        reached = {min(s)}
        while True:
            new = (s & set().union(*(adj[i] for i in reached))) - reached
            if not new:
                break
            reached |= new
        if reached != s:
            continue
        size = len(s)
        boundary = len(set().union(*(adj[i] for i in s)) - s)
        counts = [len(s.intersection(row)) for row in rows]
        gamma = len(rows)-counts.count(0)
        check(boundary <= 3*gamma-4*size and gamma <= 3*size+1, "boundary")
        ordinary[size] += 1
        if 1 not in counts:
            check(gamma <= 2*size and boundary <= 2*size, "dense")
            dense[size] += 1
        for p, mass in masses.items():
            w = p**(size-1)*(1-p)**boundary
            for i in s:
                mass[i] += w
    for mass in masses.values():
        check(all(x == 1 for x in mass), "components do not partition rooted samples")
    for k in range(1, n+1):
        a = sum(F(count, 60**(j-1)) for j, count in ordinary.items() if j >= k)
        b = sum(F(count, 60**(2*j)) for j, count in dense.items() if j >= k)
        check(a <= F(6, 5)**8*F(n, k)*F(1, 4)**(k-1), "ordinary sum")
        check(b <= F(n, 3*k)*F(3, 1600)**k, "dense sum")
    print(f"Host {kind}, {n} names. Connected sets {sum(ordinary.values())}, "
          f"no unary line {sum(dense.values())}. All rooted masses and cutoffs checked.")


def four_variables():
    # Keep 0,1,2,3 free. The two occurrences for each pair u,v read
    # a singleton w to impose uv = w^(-1), with identity targets.
    # On a four-cycle every proper subset is a forest.
    pairs = [(i, j) for i, j, _ in octahedron()]
    check(len(pairs) == 8 and len(set(pairs)) == 4, "pair structure")
    witness = [cycles[0], cycles[1], cycles[2], one]
    h = [mul[witness[u]][witness[v]] for u, v in pairs]
    counts = []
    for shift in G:
        targets = h[:-2] + [mul[h[-1]][shift]]*2
        pins = [inv[t] for t in targets]
        check(all(mul[t][w] == one for t, w in zip(targets, pins)), "singleton targets")
        # A repeated line is consistent and every connected triple is a path.
        for center in range(4):
            for value in G:
                readings = {}
                for (u, v), t in zip(pairs, targets):
                    if center == u:
                        other, symbol = v, mul[inv[value]][t]
                    elif center == v:
                        other, symbol = u, mul[t][inv[value]]
                    else:
                        continue
                    check(readings.setdefault(other, symbol) == symbol, "local inconsistency")
                check(len(readings) == 2, "wrong local star")
        total = 0
        for x in G:
            z = mul[inv[x]][targets[0]]
            y = mul[targets[4]][inv[z]]
            w = mul[inv[x]][targets[2]]
            vals = (x, y, z, w)
            total += all(mul[vals[u]][vals[v]] == t for (u, v), t in zip(pairs, targets))
        check(total == (60 if shift == one else 0), "cycle constraint")
        counts.append(total)
    print(f"Four free A5 variables. All {len(counts)} displays pass every three-variable test. "
          f"Feasible {sum(bool(x) for x in counts)}, infeasible {counts.count(0)}.")


if __name__ == "__main__":
    for kind in (0, 1, 2):
        census(kind)
    four_variables()
