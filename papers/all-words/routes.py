#!/usr/bin/env python3
"""Check routing, then both cut matrices for fixed and moving blocks."""

from itertools import product
from math import factorial

from active import check, evaluate
from frozen import basis, violations
from twopass import reachable


def permutations(n):
    if n == 1:
        return {(0,)}
    if n == 2:
        return {(0, 1), (1, 0)}
    sub = permutations(n//2)
    patterns = list(product((0, 1), repeat=n//2))
    orders = [tuple(2*i+bit for i, b in enumerate(p) for bit in (b, 1-b))
              for p in patterns]
    found = set()
    for order in orders:
        for u, v in product(sub, repeat=2):
            mid = [order[2*i+bit] for pair in zip(u, v) for bit, i in enumerate(pair)]
            for last in orders:
                found.add(tuple(mid[i] for i in last))
    check(len(found) == factorial(n), "not rearrangeable")
    return found


def circuit(switches):
    data = list(range(1, 9))
    n = len(data)+len(switches)
    gates = {}

    def add(op, a, b):
        j = n+len(gates)+1
        gates[j] = op, a, b
        return j

    def mux(control, a, b):
        return add("or", add("and", -control, a), add("and", control, b))

    def apply(wires, order):
        for c, (i, j) in order:
            a, b = wires[i], wires[j]
            wires[i], wires[j] = mux(c, a, b), mux(c, b, a)
        return wires

    forward = list(enumerate(switches, 9))
    x = apply(data.copy(), forward)
    classes = [add("and", -x[i], -x[i+1]) for i in range(0, 8, 2)]
    pairs = [add("and", classes[i], classes[i+1]) for i in (0, 2)]
    t = add("and", *pairs)
    y = [add("and", -t, add("or", b, t)) for b in x]
    restored = apply(y.copy(), reversed(forward))
    out, *tail = restored
    for b in tail:
        out = add("or", add("and", out, -b), add("and", -out, b))
    return n, gates, classes, pairs, t, y, restored, out


def test(switches, moving):
    n, gates, classes, pairs, t, y, restored, out = circuit(switches)
    values = {w: evaluate(n, gates, w, {}) for w in range(1 << n)}
    for w, v in values.items():
        check(all(v[i] == v[b] for i, b in enumerate(restored, 1)), "identity")
        check(v[out] == (w & 255).bit_count() % 2, "wrong parity")
    partitions, matrices, records = set(), set(), set()
    controls = set(range(9, n+1))
    for w in range(0, 1 << n, 256):
        order = list(range(1, 9))
        for bit, (i, j) in enumerate(switches, 8):
            if w & (1 << bit):
                order[i], order[j] = order[j], order[i]
        groups = [frozenset(order[i:i+2]) for i in range(0, 8, 2)]
        partitions.add(frozenset(groups))
        v = values[w]
        check(v[t] and not any(v[g] for g in y), "nominal word")
        for bit in y:
            op, a, b = gates[bit]
            check(op == "and" and a == -t and v[b], "conjunction not forced")
        for c, group in zip(classes, groups):
            check(c in reachable(gates, v, group | controls), "routing proof")
        check(out in reachable(gates, v, set(pairs) | controls), "upper proof")
        flips = [w ^ (1 << i) for i in range(8)]
        for g in gates:
            if g <= classes[-1]:
                check(sum(values[f][g] != v[g] for f in flips) <= 2, "early pivot")
        for c, group in zip(classes, groups):
            check({i+1 for i, f in enumerate(flips) if v[c] != values[f][c]} == group,
                  "missing class changes")
        cut = pairs+[out]
        claims = {g: v[g] for g in cut}
        records.add(tuple(claims.items()))
        frozen = {f: evaluate(n, gates, f, claims) for f in flips}
        b = violations(gates, claims, frozen, flips)
        live = {g: [values[f][g]-v[g] for f in flips] for g in cut}
        check(live[out] == [1]*8 and b[out] == [0]*8, "output columns")
        for j, g in enumerate(pairs):
            tile = groups[2*j] | groups[2*j+1]
            check(b[g] == [int(i in tile) for i in range(1, 9)], "pair support")
            check(live[g] == [-z for z in b[g]], "live signs")
        matrices.add(tuple(tuple(matrix[g]) for matrix in (live, b) for g in cut))
        for matrix in (live, b):
            for prime in (2, 3, 5):
                check(len(basis(matrix, cut, prime)) == 2, "rank")
    check(len(records) == 1, "record changed")
    if moving:
        check(len(partitions) == 4 and len(matrices) == 4, "moving blocks")
    else:
        check(len(partitions) == 9 and len(matrices) == 1, "splits")
    print(f"Routing: {len(values)} physical words, {len(partitions)} partitions, "
          f"{len(matrices)} matrix pair(s), {len(records)} fixed record.")


if __name__ == "__main__":
    print(f"Network: {len(permutations(8))} permutations on eight wires.")
    test([(1, 2), (1, 3), (5, 6), (5, 7)], False)
    test([(1, 5), (3, 7)], True)
