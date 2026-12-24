"""Finite checks for Separating graphs and graphings.

Python >=3.10, NumPy, SciPy. Run with assertions enabled.
All simple labelled graphs of orders 1..5, all k from 1 to n.
HiGHS proposes LP certificates. All reported costs are checked over Q.
The graphing arguments are not verified by these finite checks.
"""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog


def rational(v):
    return [Q(float(z)).limit_denominator(10000) for z in v]


def certificate(nodes, groups, costs, exact):
    # Raw objective sum_A x_A * |boundary A|, without 1/(2n).
    incidence = [[int(bool(i & group)) for group in groups] for i in nodes]
    a = np.array(incidence)
    one = np.ones(len(nodes))
    if exact:
        sol = linprog(costs, A_eq=a, b_eq=one, method="highs")
    else:
        sol = linprog(costs, A_ub=-a, b_ub=-one, method="highs")
    assert sol.success
    x = rational(sol.x)
    y = rational(sol.eqlin.marginals if exact else -sol.ineqlin.marginals)
    assert min(x) >= 0 and (exact or min(y) >= 0)
    for row in incidence:
        coverage = sum(w for w, flag in zip(x, row) if flag)
        assert (coverage == 1 if exact else coverage >= 1)
    for group, price in zip(groups, costs):
        assert sum(w for w, i in zip(y, nodes) if group & i) <= price
    assert sum(c*w for c, w in zip(costs, x)) == sum(y)
    return sum(y)


def graph(nodes, edges):
    full = sum(nodes)
    size = int.bit_count

    def inside(mask):
        return sum(mask & e == e for e in edges)

    def cut(mask):
        return sum((mask & e).bit_count() == 1 for e in edges)

    def connected(mask):
        reached = mask & -mask
        while True:
            old = reached
            for edge in edges:
                if mask & edge == edge and edge & reached:
                    reached |= edge
            if old == reached:
                return reached == mask

    subsets = range(1, full+1)
    bd = [cut(x) for x in range(full+1)]
    conn = [s for s in subsets if connected(s)]
    for k in range(1, len(nodes)+1):
        groups = [s for s in conn if size(s) <= k]
        costs = [bd[s] for s in groups]
        part = certificate(nodes, groups, costs, True)
        cover = certificate(nodes, groups, costs, False)

        @lru_cache(None)
        def partitions(rem):
            if rem == 0:
                return [()]
            first = rem & -rem
            return [(s,)+p for s in groups if s & first and s & rem == s
                    for p in partitions(rem ^ s)]

        # Largest expansion witness at threshold a/b. It suffices to
        # test connected subsets of the candidate.
        def witness(w, a=1, b=1):
            return all(b*(inside(w) - inside(f) - inside(w ^ f)) >= a*size(f)
                       for f in groups if f & w == f)

        largest = max(size(w) for w in range(full+1) if witness(w))
        # A duplicate singleton of price 2 encodes the extra dual cap z_v <= 2.
        caps = groups + nodes
        prices = costs + [2]*len(nodes)
        pos = certificate(nodes, caps, prices, False)
        signed = certificate(nodes, caps, prices, True)
        low = max(size(w) for w in range(full+1) if witness(w, 2, 3))
        high = max(size(w) for w in range(full+1) if witness(w, 2, 1))
        assert 2*high <= pos <= signed <= 2*low + Q(4*len(nodes), 3)
        assert pos <= cover and signed <= part
        neighbors = {i: [e ^ i for e in edges if e & i] for i in nodes}
        degree_bound = max(1, max(map(len, neighbors.values())))

        def spatial(degree):
            # Integer numerators of A^r g, with denominator 2(1+2D)^r.
            support = sum(i for i in nodes if degree[i])
            z = degree
            scale = 2
            D = degree_bound
            for r in range(len(nodes)+1):
                assert all((z[i] >= 1) == bool(support & i) for i in nodes)
                assert all(sum(z[i] for i in nodes if i & f) <= scale*bd[f]
                           for f in groups)
                assert size(support)*(D+1)**r >= largest*((D+1)**r-D**r)
                support |= sum(i for i in nodes if any(j & support for j in neighbors[i]))
                z = {i: z[i]+sum(z[j] for j in neighbors[i]) for i in nodes}
                scale *= 1+2*D

        stable = 0
        best = len(edges)+1
        for blocks in partitions(full):
            boundary = [e for e in edges if not any((e & b) == e for b in blocks)]
            best = min(best, len(boundary))
            if any(sum((e & s) == e for e in boundary) >
                   sum((e & s).bit_count() == 1 for e in edges if e not in boundary)
                   for s in groups):
                continue
            stable += 1
            degree = {i: sum(bool(i & e) for e in boundary) for i in nodes}
            assert sum(degree.values()) == 2*len(boundary)
            assert all(sum(degree[i] for i in nodes if i & s) <= 2*bd[s]
                       for s in subsets if size(s) <= k)
            assert len(boundary) <= cover
            spatial(degree)
        assert stable and cover <= part <= 2*best <= 2*cover

        yield stable, part, cover, best


def splits(n, m=1):
    if n == 0:
        yield ()
    for j in range(m, n+1):
        for rest in splits(n-j, j):
            yield (j,)+rest


def constants():
    distributions = list(splits(10))
    assert len(distributions) == 42
    for r in distributions:
        u = sum(i-1 for i in r)
        defect = sum((i-1)*(10-i) for i in r)
        assert 10*u-defect == sum(i*(i-1) for i in r)
        assert defect == 0 if len(r) in (1, 10) else defect >= 8
    threshold = Q(1, 30)
    assert 1-Q(5, 9)-threshold*Q(10, 8) == Q(29, 72) > Q(2, 5)
    assert Q(2, 5)**2-Q(3, 5)*Q(2, 5)*Q(3, 5) > threshold/5
    assert 10+90+810 == 910 and Q(5, 910) < threshold
    print("PASS  42 local patterns and numerical margins for the graphing argument")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    graphs = cases = stable = gaps = 0
    worst = Q(1)
    for n in range(1, 6):
        nodes = [1 << i for i in range(n)]
        pairs = [u | v for u, v in combinations(nodes, 2)]
        for flags in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (flags >> i) & 1]
            graphs += 1
            for k, (count, part, cover, best) in enumerate(graph(nodes, edges), 1):
                cases += 1
                stable += count
                gaps += int(part > cover)
                if cover:
                    worst = max(worst, part/cover)
                if k == n-1 and n >= 3 and edges == [1 | v for v in nodes[1:]]:
                    assert (part, cover, best) == (2, Q(n-1, n-2), 1)
                if k == n-1 and n >= 2 and edges == pairs:
                    assert (part, best) == (n, n-1)
                if (k == n-1 and n >= 3 and
                        all(sum(bool(i & e) for e in edges) == 2 for i in nodes)):
                    # Up to order five, every simple 2-regular graph is one cycle.
                    assert part == cover == Q(2*n, n-1) and best == 2
    assert (graphs, cases, stable, gaps, worst) == (1099, 5405, 12043, 174, Q(3, 2))
    print(f"PASS  {graphs} labelled graphs, {cases} graph/k pairs, {4*cases} rational LP checks")
    print(f"PASS  {stable} stable partitions, all boundary and spatial certificates valid")
    print(f"PASS  strict gap for {gaps} graph/k pairs, largest partition/cover ratio = {worst}")
    constants()


if __name__ == "__main__":
    main()
