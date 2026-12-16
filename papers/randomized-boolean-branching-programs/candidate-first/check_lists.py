"""Finite checks for lists.tex, Python 3.10+ with assertions enabled.

The ten-bit example uses parity labels. The asymptotic construction uses
independent labels on small collections of arguments. These checks test
identities and implications in the proof, not the asymptotic existence claim.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from fractions import Fraction
from random import Random


def toy():
    n, d, j = 10, 5, 4
    rng = Random(94)
    ranks = [[rng.randrange(n-depth) for depth in range(d) for _ in range(1 << depth)]
             for z in range(2)]
    def path(x, z):
        rest = list(range(n))
        node = 1
        for _ in range(d):
            pos = rest.pop(ranks[z][node-1])
            node = 2*node + ((x >> pos) & 1)
        return (node.bit_count()-1) & 1

    N = 1 << n
    cols = [sum(1 << x for x in range(N) if (x >> i) & 1) for i in range(n)]
    all_x = (1 << N) - 1
    buckets = [0]*4
    for x in range(N):
        z = x.bit_count() & 1
        buckets[2*z+path(x,z)] |= 1 << x
    assert all(B.bit_count() == N//4 for B in buckets)
    def cells(J):
        masks = [all_x]
        for i in J:
            masks = [p for M in masks for p in (M & ~cols[i], M & cols[i])]
        return masks
    costs = []
    mu = 1 << (n-j-2)
    for J in combinations(range(n), j):
        count = 0
        for M in cells(J):
            for B in buckets:
                F = M & B
                worst = max([abs(F.bit_count() - mu)] +
                            [abs((F & c).bit_count() - mu//2)
                             for i,c in enumerate(cols) if i not in J] +
                            [abs((F & ~c).bit_count() - mu//2)
                             for i,c in enumerate(cols) if i not in J])
                count += int(8*worst > 3*mu)
        costs.append(count)
    # A nonadaptive observer can choose a different set for each y.
    best = [0]*4
    for R in combinations(range(n), d):
        masks = cells(R)
        for y, B in enumerate(buckets):
            assert all((M & (B | buckets[y^1])).bit_count() == N >> (d+1)
                       for M in masks)
            best[y] = max(best[y], sum(max(0, 4*(M & B).bit_count() - (N >> d))
                                       for M in masks))
    fixed = Fraction(sum(best), 4*N)
    real = ideal = 0
    for x in range(N):
        for y in range(4):
            ok = path(x, y//2) == y % 2
            ideal += int(ok)
            real += int(ok and (buckets[y] >> x) & 1)
    gap = Fraction(real, N) - Fraction(ideal, 4*N)
    assert gap == Fraction(1, 2) and fixed < gap
    assert (len(costs), max(costs), sum(costs)) == (210, 26, 2270)
    print(f"Ten bits: {len(costs)} sets, {sum(costs)} listed pairs, peak {max(costs)} of 64")
    print(f"One round: {fixed}, adaptive replay: {gap}")


def compressed():
    # A partition by an adaptive three-query tree in six bits.
    # A cell is a mask of specified coordinates and their values.
    n, h = 6, 2
    cells = []
    for a, b, c in product(range(2), repeat=3):
        i, k = 1+a, 3+(a+b)
        cells.append((1 | (1 << i) | (1 << k), a | (b << i) | (c << k)))
    unit = 1 << (n+h)
    initial = [(j, unit >> M.bit_count(), M) for j, (M, _) in enumerate(cells)]
    trials = dummies = checks = 0

    def simulate(queries, r, compress):
        nonlocal dummies, checks
        weights = Counter()
        for u, v in product(range(2), repeat=h):
            masses = initial
            for t, (query, bit) in enumerate(((queries[0], u), (queries[1+u], v))):
                s = h-t
                masses = [(j, p, M) for j, p, M in masses if r <= M.bit_count() <= r+s]
                assert sum(p for j, p, M in masses) <= unit >> t
                assert all(p == unit >> (t+M.bit_count()) for j, p, M in masses)
                costs = [sum(p for j, p, M in masses if M >> i & 1) for i in range(n)]
                listed = {i for i in range(n) if (costs[i] << (r+s)) >= unit >> t}
                assert len(listed) <= (r+s) << (r+s)
                checks += 1
                if compress and query not in listed:
                    dummies += 1
                    masses = [(j, p//2, M) for j, p, M in masses]
                else:
                    child = []
                    for j, p, M in masses:
                        if not ((M >> query) & 1):
                            child.append((j, p//2, M))
                        elif (cells[j][1] >> query) & 1 == bit:
                            child.append((j, p, M ^ (1 << query)))
                    masses = child
            for j, p, M in masses:
                if M.bit_count() == r:
                    weights[j, 2*u+v] += p
                    assert p == unit >> (h+r)
        return weights

    for qs in product(range(n), repeat=3):
        if qs[0] in qs[1:]:
            continue
        direct = Counter()
        for x in range(1 << n):
            j, = [j for j, (M, a) in enumerate(cells) if x & M == a]
            a = (x >> qs[0]) & 1
            b = (x >> qs[1+a]) & 1
            r = (cells[j][0] & ~((1 << qs[0]) | (1 << qs[1+a]))).bit_count()
            direct[r, j, 2*a+b] += 1 << h
        for r in range(1, 4):
            true = simulate(qs, r, False)
            approx = simulate(qs, r, True)
            assert true == Counter({(j, v): p for (b, j, v), p in direct.items() if b == r})
            err = sum(abs(true[k]-approx[k]) for k in true.keys() | approx.keys())
            assert (err << r) <= 2*unit
            for j in range(len(cells)):
                assert sum(p for (i, _), p in approx.items() if i == j) <= unit//8
            trials += 1
    assert dummies
    print(f"Compression: {trials} comparisons, {checks} node visits, {dummies} dummy moves")


def histories():
    # Enumerate sets by missed positions, then count possible suffix
    # sets after a split, including the case of identical read sets.
    single = pairs = 0
    for d in range(2, 8):
        for h in range(1, d):
            j = d-h
            R = set(range(d))
            values = Counter(len(set(J)-R) for J in combinations(range(2*d), j))
            for b in range(j+1):
                assert values[b] == comb(d, h+b)*comb(d, b)
                single += values[b]
        for L in range(d):
            A = set(range(L))
            hist = Counter(len(A-set(C)) for C in combinations(range(d+L), L))
            for a in range(L+1):
                assert hist[a] == comb(L, a)*comb(d, a)
                pairs += hist[a]
    print(f"History counts: {single} single-set cases, {pairs} suffix pairs")


def split():
    # For every assignment with enough mass, check the common-prefix
    # dichotomy by replaying the histories on a small address tree.
    n, d, j, t = 10, 5, 4, 3
    rng = Random(100)
    ranks = [rng.randrange(n-depth) for depth in range(d) for _ in range(1 << depth)]
    paths = []
    for word in product((0, 1), repeat=d):
        unused, positions, node = list(range(n)), [], 1
        for bit in word:
            positions.append(unused.pop(ranks[node-1]))
            node = 2*node+bit
        paths.append((word, positions))
    trials = common = early = 0
    for J in combinations(range(n), j):
        for a in product((0, 1), repeat=j):
            given = dict(zip(J, a))
            compatible = [(w, P) for w, P in paths
                          if all(given.get(i, b) == b for i, b in zip(P, w))]
            missed = lambda P: len(set(J) - set(P))
            mass = lambda P: 1 << (j - missed(P))
            assert sum(mass(P) for w, P in compatible) == 1 << d
            for u0 in (1, 2, 3):
                near = [(w, P) for w, P in compatible if missed(P) < u0]
                trials += 1
                if sum(mass(P) for w, P in near) <= (1 << (d-2)):
                    continue
                w, P = near[0]
                i = next((b+1 for b in range(t) if any(v[b] != w[b] for v, _ in near)), None)
                if i is None:
                    assert len(set(P[:t])-set(J)) <= 2
                    common += 1
                else:
                    assert len(set(P[:i])-set(J)) <= 2 and P[i-1] not in given
                    early += 1
    assert common and early
    print(f"Split: {trials} tests, {common} common histories, {early} early splits")


if __name__ == "__main__":
    toy()
    compressed()
    histories()
    split()
