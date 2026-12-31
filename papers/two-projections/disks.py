#!/usr/bin/env python3
"""Finite checks for A5 product disks, fixed corners and local gauge factors.

Run with python3 -B disks.py (standard library). Check one contour for every
logical triple, then test two disks sharing names under seeded gauge changes.
The factor tests use selected examples. They do not sample a simultaneous
contraction of an entire certificate or establish an asymptotic bound.
"""

from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def even(x):
    return sum(a > b for i, a in enumerate(x) for b in x[i+1:]) % 2 == 0


# Permutations act from right to left. Labels are indices in A5.
A5 = [x for x in permutations(range(5)) if even(x)]
INDEX = {x: i for i, x in enumerate(A5)}
G = range(len(A5))
ONE = INDEX[tuple(range(5))]
CYCLE = INDEX[(0, 1, 3, 4, 2)]
M = [[INDEX[tuple(x[i] for i in y)] for y in A5] for x in A5]
INV = [INDEX[tuple(x.index(i) for i in range(5))] for x in A5]
SIDES = range(9)
FIELDS = (2, 3, 5, 7)


def mul(*labels):
    value = ONE
    for x in labels:
        value = M[value][x]
    return value


def fill(h, target):
    """Put the entire defect b^(-1) product(h) on the last central face."""
    p = [ONE] * 9
    q = [M[INV[x]][target if i == 0 else ONE] for i, x in enumerate(h)]
    r = [INV[x] for x in q]
    s = [ONE]
    for i in range(8):
        s.append(M[s[-1]][r[i]])
    return h, p, q, r, s


def check_faces(labels, target, defect):
    h, p, q, r, s = labels
    for i in SIDES:
        j = (i + 1) % 9
        check(M[M[h[i]][q[i]]][INV[p[i]]] == (target if i == 0 else ONE), "outer face")
        check(M[M[p[j]][INV[r[i]]]][INV[q[i]]] == ONE, "middle face")
        check(M[M[s[i]][r[i]]][INV[s[j]]] == (defect if i == 8 else ONE), "central face")


def check_triples():
    counts = Counter()
    for x, y, z in product(G, repeat=3):
        h = (ONE, ONE, x, ONE, ONE, y, ONE, ONE, z)
        target = x  # This tests every pair of target and defect equally often.
        defect = mul(INV[target], x, y, z)
        check_faces(fill(h, target), target, defect)
        counts[target, defect] += 1
    check(len(counts) == 3600 and set(counts.values()) == {60}, "target coverage")
    print(f"Checked 27 faces for each of {sum(counts.values())} logical triples.")
    print("All 3600 pairs of target and central defect occur 60 times each.")


# Disk d uses the same three triangles in a different order. Only the
# contour vertices 0 through 6 are shared. Vertex 0 is the common base.
ORDERS = ((0, 1, 2), (1, 2, 0))
BASE = 0


def corners(name):
    return BASE, 2 * name + 1, 2 * name + 2


def endpoints(d):
    """Directed edges H, P, Q, R and S in the order returned by fill."""
    u = [x for name in ORDERS[d] for x in corners(name)]
    w = list(range(7 + 10*d, 16 + 10*d))
    center = 16 + 10*d
    next_u, next_w = u[1:] + u[:1], w[1:] + w[:1]
    return (zip(u, next_u), zip(u, w), zip(next_u, w), zip(w, next_w), zip([center]*9, w))


def check_neighborhoods(edges, kinds, counts, candidates):
    neighbors = defaultdict(set)
    for u, v in edges:
        check(u < v and v not in neighbors[u], "contracted graph is not simple")
        neighbors[u].add(v)
        neighbors[v].add(u)
        if u != BASE:
            candidates.add(tuple(sorted((kinds[u], kinds[v]))))
    check(set(neighbors) - {BASE} == set(kinds), "missing gauge vertex")
    # Enumerate all active subsets at each vertex. A radial edge either
    # supplies a singleton or is charged to a pair at this endpoint.
    for v, kind in kinds.items():
        local = sorted(neighbors[v])
        for flags in product((False, True), repeat=len(local)):
            active = {x for x, flag in zip(local, flags) if flag}
            counts["patterns"] += 1
            if BASE not in active:
                continue
            others = active - {BASE}
            if others:
                check(v in neighbors[min(others)], "missing pair")
                counts["charged"] += 1
            else:
                counts["singletons"] += 1
                candidates.add((kind,))


def check_pair(pinned, rng, counts, candidates, first):
    fixed = {BASE}.union(*(corners(name) for name in pinned))
    gauge = [ONE if i in fixed else rng.choice(G) for i in range(27)]
    left = [tuple(rng.choices(G, k=3)) for _ in range(3)]
    right = left.copy()
    # Each pinned name takes different values on its two occurrences.
    for name in pinned:
        x, y, z = left[name]
        right[name] = M[x][CYCLE], M[INV[CYCLE]][y], M[z][CYCLE]
        check(all(a != b for a, b in zip(left[name], right[name])), "unchanged pinned side")
        check(mul(*left[name], CYCLE) == mul(*right[name]), "incorrect pinned product")
        counts["split"] += 1

    groups, kinds = defaultdict(list), {}
    loops = 0
    for d, order in enumerate(ORDERS):
        labels = (left, right)[d]
        h = tuple(x for name in order for x in labels[name])
        target = rng.choice(G)
        center = 16 + 10*d
        kinds[center] = "center"
        for name in order:
            for v in corners(name)[1:]:
                if v not in fixed:
                    kinds[v] = "corner"
        transformed = []
        for kind, (arcs, row) in enumerate(zip(endpoints(d), fill(h, target))):
            new_row = []
            for i, ((u, v), label) in enumerate(zip(arcs, row)):
                if kind == 0:
                    kinds[7 + 10*d + i] = f"w{int(u in fixed) + int(v in fixed)}"
                x = mul(INV[gauge[u]], label, gauge[v])
                new_row.append(x)
                check(INV[x] == mul(INV[gauge[v]], INV[label], gauge[u]), "inverse")
                a, b = BASE if u in fixed else u, BASE if v in fixed else v
                if a == b:
                    check(a == BASE and kind == 0 and x == label, "nonconstant loop")
                    loops += 1
                else:
                    groups[tuple(sorted((a, b)))].append((kind, d, i, label, x))
            transformed.append(new_row)
        defect = mul(INV[target], *h)
        check_faces(transformed, target, mul(INV[gauge[center]], defect, gauge[center]))
        for i in (0, 3, 6):
            check(mul(*transformed[0][i:i+3]) == mul(*h[i:i+3]), "triangle product")
        counts["disks"] += 1

    check(loops == 6 * len(pinned), "loop count")
    pairs = 0
    for (a, v), group in groups.items():
        if group[0][0] == 0:  # Both disks read the same free contour label.
            check(len(group) == 2 and [g[:2] for g in group] == [(0, 0), (0, 1)]
                  and group[0][3:] == group[1][3:], "shared contour label")
        elif len(group) > 1:
            check(a == BASE and [g[0] for g in group] == [1, 2], "unexpected parallel edges")
            p, q = group
            check(p[1:3] == q[1:3] and ORDERS[p[1]][p[2] // 3] in pinned, "free parallel rays")
            check(p[3:] == (ONE, gauge[v]) and q[4] == M[q[3]][gauge[v]], "merged rays")
            pairs += 1
    check(pairs == 6 * len(pinned), "parallel pair count")
    counts["pairs"] += pairs
    if first:
        check_neighborhoods(groups, kinds, counts, candidates)


def check_contractions():
    rng = Random(2471)
    counts, candidates = Counter(), set()
    for mask in range(8):
        pinned = {i for i in range(3) if mask & (1 << i)}
        for trial in range(40):
            check_pair(pinned, rng, counts, candidates, trial == 0)
    singles = {c[0] for c in candidates if len(c) == 1}
    check(singles == {"corner", "w1", "w2"}, "singleton types")
    check({x for c in candidates if len(c) == 2 for x in c}
          == {"corner", "center", "w0", "w1", "w2"}, "pair types")
    print(f"All 8 pinned subsets, 40 trials each. Checked {counts['disks']} gauged disks, "
          f"{counts['split']} split names and {counts['pairs']} merged pairs of rays.")
    print(f"Checked {counts['patterns']} local activation patterns, {counts['singletons']} "
          f"singleton cases and {counts['charged']} assignments to pairs.")
    print(f"Observed {len(singles)} singleton types and {len(candidates)-len(singles)} pair types.")


def check_factors():
    # A nowhere-zero rank-one table f(xy) would make f/f(1) a homomorphism
    # into the multiplicative group of the field. Check the commutator set.
    commutators = {mul(INV[r], INV[s], r, s) for r, s in product(G, repeat=2)}
    check(len(G) == 60 and commutators == set(G), "commutator coverage")
    merges = pairs = forms = 0
    for h in G:
        check({M[INV[r]][h] for r in G} == set(G) == set(M[h]), "reindexing")
        for q in FIELDS:
            f = [1 + int(i == ONE) if q > 2 else int(i != ONE) for i in G]
            # Test products of parallel factors with three distinct outcomes.
            a = f if q > 2 else [1] * 60
            for target in (f, [0] * 60, [1] * 60):
                b = [target[r] * pow(a[r], -1, q) % q for r in M[INV[h]]]
                check([a[r] * b[M[h][r]] % q for r in G] == target, "factor merge")
                merges += 1
            values = {f[r] * f[M[M[INV[r]][h]][s]] * f[s] % q for r, s in product(G, repeat=2)}
            check(len(values) > 1, "two-gauge example")
            pairs += 1
    for q in FIELDS:
        for x, y in permutations(range(q), 2):
            # On the span of 1 and a nonconstant function taking values x, y,
            # these are all normalized linear forms, one of which kills it.
            values = [(t*x + (1-t)*y) % q for t in range(q)]
            check(sorted(values) == list(range(q)), "uniform image")
            forms += 1
    print("All 60 elements of A5 occur as commutators.")
    print(f"Checked {merges} factor merges, {pairs} two-gauge examples and {forms} "
          f"pairs of distinct values over prime fields of orders {FIELDS}.")


if __name__ == "__main__":
    check_triples()
    check_contractions()
    check_factors()
