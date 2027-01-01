#!/usr/bin/env python3
"""Exercise the overlapping updates of (3) on one circuit and two covers."""

from itertools import product

from active import check, evaluate
from frozen import basis, violations
from twopass import reachable


N = 8
DATA = tuple(range(1, N + 1))
CATALOGUE = [
    ((2, 4), (5, 6)),
    ((1, 2), (3, 4)),
    ((1, 3), (6, 8)),
    ((2, 3, 5), (1, 4, 8)),
    ((1, 4, 5, 6), (2, 3, 7, 8)),
    ((1, 2, 4, 6), (3, 5, 7, 8)),
    ((3, 5), (4, 6)),
]
COVERS = ((1, 4), (2, 5))


def make():
    gates = {}

    def combine(op, inputs):
        wire, *tail = inputs
        for other in tail:
            j = N + len(gates) + 1
            gates[j] = op, wire, other
            wire = j
        return wire

    def parity(inputs):
        y, *rest = inputs
        for x in rest:
            y = combine("or", [combine("and", [y, -x]), combine("and", [-y, x])])
        return y

    y = {i: i for i in DATA}
    roots = {}
    updates = []
    for step, sides in enumerate(CATALOGUE):
        old = y.copy()
        p = [parity([old[i] for i in side]) for side in sides]
        for j, side in enumerate(sides):
            for i in side:
                a, b = p[j], p[1-j]
                prev = old[i]
                tests = tuple(product((a, -a), (b, -b)))
                positive = [combine("and", [prev, u, v]) for u, v in tests]
                h = combine("or", positive)
                negative = [combine("and", [-prev, -h, u, v]) for u, v in tests]
                f = combine("or", negative)
                y[i] = combine("and", [combine("or", [prev, h]), -f])
                roots[step, i] = positive + negative
                updates.append((prev, y[i]))
    return gates, y, updates, roots, parity(list(y.values()))


def test():
    gates, y, updates, roots, out = make()
    values = {w: evaluate(N, gates, w, {}) for w in range(1 << N)}
    cuts = ranks = passes = side_proofs = recovered = 0
    for word, v in values.items():
        check(v[out] == word.bit_count() % 2, "wrong answer")
        check(all(v[i] == v[y[i]] for i in DATA), "identity")
        # Each skipped update has a proof through its own preceding wire.
        for prev, new in updates:
            check(new in reachable(gates, v, [prev]), "skipping an update")
            passes += 1
        flips = [word ^ (1 << i) for i in range(N)]
        for cover in COVERS:
            covered = set()
            expected = {}
            for step in cover:
                sides = CATALOGUE[step]
                fresh = [set(side) - covered for side in sides]
                check(all(len(side) == 2 for side in fresh), "two fresh pairs")
                current = set.union(*fresh)
                support = set(sum(sides, ()))
                # A child can stop at an earlier selected root or a fresh leaf.
                local = [reachable(gates, v, side | set(expected)) for side in fresh]
                for i in sorted(current):
                    root, = [g for g in roots[step, i] if v[g]]
                    j = int(i in fresh[1])
                    op, own, other = gates[root]
                    check(op == "and" and own in local[j] and abs(other) in local[1-j],
                          "children cross classes")
                    check(y[i] in reachable(gates, v, [root]), "no path through entry")
                    expected[root] = (support, current)
                    side_proofs += 2
                covered |= current
            check(covered == set(DATA), "missed data")
            # Every parity proof uses every restored bit, hence every chosen root.
            cut = list(expected) + [out]
            claims = {g: v[g] for g in cut}
            frozen = {w: evaluate(N, gates, w, claims) for w in flips}
            b = violations(gates, claims, frozen, flips)
            live = {g: [values[w][g] - v[g] for w in flips] for g in cut}
            for g, (support, current) in expected.items():
                check(live[g] == [-int(i in support) for i in DATA], "live support")
                check(b[g] == [int(i in current) for i in DATA], "frozen support")
            check(not any(b[out]), "frozen output")
            # No freezing or proof choices enter the ordinary assignment.
            pivots = sorted({next(g for g in sorted(cut) if live[g][i])
                             for i in range(N)})
            check(len(pivots) == 2, "pivot count")
            assignment = [next(g for g in pivots if live[g][i]) for i in range(N)]
            for g in pivots:
                rows = [int(j == g) for j in assignment]
                check(sum(rows) == 4 and rows == b[g], "ordinary assignment")
            recovered += 1
            for prime in (2, 3, 5):
                for matrix in (live, b):
                    check(len(basis(matrix, cut, prime)) == len(cover), "rank")
                    ranks += 1
            cuts += 1
    print(f"Ordinary assignments: {recovered} recovered block partitions.")
    print(f"Serial updates: {len(values)} words, {passes} skipped proofs, "
          f"{side_proofs} child proofs, {cuts} cuts, {ranks} rank checks.")


if __name__ == "__main__":
    test()
