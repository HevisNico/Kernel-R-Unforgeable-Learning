#!/usr/bin/env python3
"""Actual signed circuit for paired tiles. Use active.py's gate convention."""

from itertools import combinations, product
from random import Random

from active import check, evaluate, graph, proofs, read
from pivots import partition
from frozen import basis, violations
from twopass import reachable

N = 8
PARTITIONS = [
    ((1, 2), (3, 4), (5, 6), (7, 8)),
    ((1, 3), (2, 4), (5, 7), (6, 8)),
    ((1, 5), (2, 6), (3, 7), (4, 8)),
]


def make():
    gates = {}

    def combine(op, inputs):
        wire, *tail = inputs
        for other in tail:
            j = N + len(gates) + 1
            gates[j] = op, wire, other
            wire = j
        return wire

    tiles = [((i,),) for i in range(1, N+1)]
    for partition in PARTITIONS:
        tiles.extend((partition[:2], partition[2:]))
    entries = []
    for tile in tiles:
        slots = sum(tile, ())
        for signs in product((-1, 1), repeat=len(slots)):
            entries.append((tile, tuple(s*i for s, i in zip(signs, slots))))
    Random(171).shuffle(entries)

    roots, prefix = {}, {}
    for tile, entry in entries:
        sides = []
        for side in tile:
            required = [l for l in entry if abs(l) in side]
            guards = [-prefix[-l] for l in required if -l in prefix]
            sides.append(combine("and", required + guards))
        root = roots[tile, entry] = combine("and", sides)
        for l in entry:
            prefix[l] = combine("or", [prefix[l], root]) if l in prefix else root

    suffix, offers = {}, {i: [] for i in range(1, N+1)}
    for tile, entry in reversed(entries):
        root = roots[tile, entry]
        w = combine("and", [root] + [-suffix[-l] for l in entry if -l in suffix])
        for l in entry:
            if l > 0:
                offers[l].append(w)
            suffix[l] = combine("or", [suffix[l], root]) if l in suffix else root

    decoders = {i: combine("or", terms) for i, terms in offers.items()}
    y = decoders[1]
    for i in range(2, N+1):
        a = combine("and", [y, -decoders[i]])
        b = combine("and", [-y, decoders[i]])
        y = combine("or", [a, b])
    return gates, roots, decoders, y


def main():
    gates, roots, decoders, out = make()
    values = {w: evaluate(N, gates, w, {}) for w in range(1 << N)}
    trials = ranks = 0
    for word, v in values.items():
        check(v[out] == word.bit_count() % 2, "parity")
        check(all(v[i] == v[d] for i, d in decoders.items()), "raw port")
        for (tile, e), j in roots.items():
            check(v[j] == all(read(v, l) for l in e), "minterm")
        flips = [word ^ (1 << i) for i in range(N)]
        for partition in PARTITIONS:
            cut = []
            for tile in (partition[:2], partition[2:]):
                e = tuple(i if v[i] else -i for i in sum(tile, ()))
                root = roots[tile, e]
                cut.append(root)
                op, left, right = gates[root]
                check(op == "and" and v[root], "two-child root")
                for side, child in zip(tile, (left, right)):
                    check(child in reachable(gates, v, side), "side proof")
                top = reachable(gates, v, [root])
                check(all(decoders[i] in top for i in sum(tile, ())), "through root")
            cut.append(out)
            claims = {j: v[j] for j in cut}
            frozen = {w: evaluate(N, gates, w, claims) for w in flips}
            b = violations(gates, claims, frozen, flips)
            live = {j: [values[w][j]-v[j] for w in flips] for j in cut}
            check(not any(b[out]), "frozen output")
            pivots = {next(j for j in sorted(cut) if live[j][i]) for i in range(N)}
            check(pivots == set(cut[:-1]), "first changes")
            for p in (2, 3, 5):
                for cols in (live, b):
                    check(len(basis(cols, cut, p)) == 2, "rank floor")
                    ranks += 1
            trials += 1
    print(f"Two sides: {trials} cuts on {len(values)} words, {ranks} rank checks.")


def fixed_tree():
    gates = {}

    def xor(u, v):
        j = N + len(gates) + 1
        gates[j] = "and", u, -v
        gates[j+1] = "and", -u, v
        gates[j+2] = "or", j, j+1
        return j+2

    classes = [xor(a, b) for a, b in PARTITIONS[0]]
    pairs = [xor(classes[i], classes[i+1]) for i in (0, 2)]
    out = xor(*pairs)
    values = {w: evaluate(N, gates, w, {}) for w in range(1 << N)}
    labels = {j: (j-1)//2 for j in range(1, N+1)}
    lists = 0
    for word, v in values.items():
        live = {j: [values[word ^ (1 << i)][j]-v[j] for i in range(N)] for j in gates}
        # Every two-pivot list has to assign four rows to each pivot.
        candidates = [j for j in gates if sum(map(bool, live[j])) >= 4]
        for a, b in combinations(candidates, 2):
            rows = [a if live[a][i] else b if live[b][i] else 0 for i in range(N)]
            if rows.count(a) != 4 or rows.count(b) != 4:
                continue
            lists += 1
            for i, j in enumerate(rows):
                check(rows[i ^ 1] == j, "block split between pivots")
                for wire in gates[j][1:]:
                    c = abs(wire)
                    check(live[c][i] == live[c][i ^ 1], "block split between children")

        cut = [j if not v[j] else next(g for g in gates[j][1:] if v[g]) for j in pairs]
        cut.append(out)
        tree = next(proofs(gates, v, out))
        names, edges = graph(tree, set())
        comp = partition(names, edges, cut, labels, None)
        check(len(set(comp.values())) == 4, "four remaining components")
        flips = [word ^ (1 << i) for i in range(N)]
        claims = {j: v[j] for j in cut}
        frozen = {w: evaluate(N, gates, w, claims) for w in flips}
        b = violations(gates, claims, frozen, flips)
        for cols in (live, b):
            for prime in (2, 3):
                check(len(basis(cols, cut, prime)) == 2, "fixed tree")
    print(f"Fixed tree: {lists} candidate lists, {len(values)} successful cuts.")


if __name__ == "__main__":
    main()
    fixed_tree()
