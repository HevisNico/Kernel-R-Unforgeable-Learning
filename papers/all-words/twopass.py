#!/usr/bin/env python3
"""Check both signs of the physical decoder and its attainable proofs."""

from itertools import product
from random import Random

from active import check, evaluate, read, subsets


def catalogue(n, entries):
    gates = {}

    def combine(op, inputs):
        wire, *rest = inputs
        for other in rest:
            j = n + len(gates) + 1
            gates[j] = op, wire, other
            wire = j
        return wire

    roots = {}
    prefix = {}
    for entry in entries:
        match = combine("and", entry)
        guard = [-prefix[-l] for l in entry if -l in prefix]
        u = roots[entry] = combine("and", [match, *guard])
        for literal in entry:
            prefix[literal] = combine("or", [prefix[literal], u]) if literal in prefix else u

    suffix, offers = {}, {j: [] for j in range(1, n+1)}
    for entry in reversed(entries):
        u = roots[entry]
        guard = [-suffix[-l] for l in entry if -l in suffix]
        w = combine("and", [u, *guard])
        for literal in entry:
            if literal > 0:
                offers[literal].append(w)
            suffix[literal] = combine("or", [suffix[literal], u]) if literal in suffix else u
    decoders = {j: combine("or", wires) for j, wires in offers.items()}
    return gates, roots, decoders


def reachable(gates, values, stops):
    """Bottom-up existence of an actual proof with leaves in stops."""
    have = set(stops)
    for j, (op, a, b) in gates.items():
        if (op, values[j]) in (("and", 1), ("or", 0)):
            ok = abs(a) in have and abs(b) in have
        else:
            ok = any(read(values, w) == values[j] and abs(w) in have for w in (a, b))
        if ok:
            have.add(j)
    return have


def main():
    # Three data positions. Every pair of readings may disagree.
    tiles = [tuple(k for i in part for k in (2*i+1, 2*i+2))
             for part in subsets(range(3)) if part]
    entries = [tuple(b*s for b, s in zip(tile, signs))
               for tile in tiles for signs in product((-1, 1), repeat=len(tile))]
    orders = [entries, entries[::-1], entries.copy()]
    Random(171).shuffle(orders[-1])
    # Offer just one assignment for each nonsingleton in a fourth order.
    orders.append([e for e in orders[-1] if len(e) == 2 or all(l > 0 for l in e)])
    counts = [0, 0]
    below = 0
    for order in orders:
        gates, roots, decoders = catalogue(6, order)
        check(len(gates) <= 6*sum(map(len, order)), "catalogue volume")
        for word in range(64):
            v = evaluate(6, gates, word, {})
            check(all(v[b] == v[y] for b, y in decoders.items()), "raw identity")
            for e, u in roots.items():
                check(v[u] == all(read(v, l) for l in e), "prefix match")
            for tile in tiles:
                entry = tuple(b if v[b] else -b for b in tile)
                if entry not in roots:
                    continue
                root = roots[entry]
                check(root in reachable(gates, v, tile), "proof below selected root")
                below += 1
                above = reachable(gates, v, [root])
                for b in tile:
                    y = decoders[b]
                    check(v[y] == v[b] and y in above, "decoder proof")
                    counts[v[b]] += 1
    print(f"Decoder: {len(orders)} orders, 64 words each, {below} local proofs.")
    print(f"Through one selected gate: {counts[0]} zeros and {counts[1]} ones.")


if __name__ == "__main__":
    main()
