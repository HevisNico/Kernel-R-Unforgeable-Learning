#!/usr/bin/env python3
"""Finite checks for the one-gate cut in a threshold decoder.

Run with Python 3.10+ and the standard library. Test every word of lengths
one through eight, including both signs of every decoded bit. The checks
include a tree decomposition below the selected gate.
"""

from itertools import combinations


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def circuit(k):
    """Data names 1 through k run from the most to the least significant."""
    d, one = 1 << k, k+1
    gates = {}

    def gate(op, a, b):
        j = one + len(gates) + 1
        gates[j] = op, a, b
        return j

    prefixes = [[one]]
    for bit in range(1, k+1):
        prefixes.append([gate(min, a, b) for a in prefixes[-1]
                         for b in (-bit, bit)])
    u, q = [one], []
    for m in prefixes[-1]:
        q.append(gate(min, u[-1], m))
        u.append(gate(min, u[-1], -q[-1]))
    t = [-one] * (d+1)
    for i in reversed(range(d)):
        t[i] = gate(max, q[i], t[i+1])
    w = [gate(min, t[i], -t[i+1]) for i in range(d)]

    # Read the last bit of the current prefix, then drop it in pairs.
    decoded, row = {}, w
    for bit in reversed(range(1, k+1)):
        out = row[1]
        for item in row[3::2]:
            out = gate(max, out, item)
        decoded[bit] = out
        if bit > 1:
            row = [gate(max, a, b) for a, b in zip(row[::2], row[1::2])]
    check(len(gates) <= 8*d, "linear size in dictionary length")
    return gates, prefixes, u, q, t, w, decoded


def evaluate(k, gates, alpha):
    """Choose one legal proof for every gate value simultaneously."""
    values, children = {}, {}

    def put(j, bit):
        values[j], values[-j] = bit, 1-bit

    for i in range(1, k+1):
        put(i, (alpha >> (k-i)) & 1)
    put(k+1, 1)
    for j, (op, a, b) in gates.items():
        put(j, op(values[a], values[b]))
        # On a failed prefix prefer the shorter failed prefix. On a
        # failed Q prefer the false U if both inputs are false.
        if values[j] == int(op is min):
            children[j] = a, b
        else:
            children[j] = (a,) if values[a] == values[j] else (b,)
        check(all(values[c] == values[j] for c in children[j]), "signed proof")
    return values, children


def upper(k, alpha, children, u, q, t, w, decoded):
    """Count leaves of unfolded trees, stopping only at the shared Q."""
    # Fresh occurrences above the cut form a forest if no data leaf
    # survives there. Count all copies without expanding the forest.
    hits = {i: 0 for i in range(1, k+2)}
    reads = {i: int(i <= k) for i in range(1, k+2)}
    for j, wires in children.items():
        stop = j == q[alpha]
        hits[j] = 1 if stop else sum(hits[abs(c)] for c in wires)
        reads[j] = 0 if stop else sum(reads[abs(c)] for c in wires)
    d = len(q)
    check(children[u[alpha+1]] == (-q[alpha],), "first false U")
    for i in range(alpha+1, d):
        check(children[q[i]] == (u[i],), "false Q above the cut")
        check(children[u[i+1]] == (u[i],), "false U chain")
    for i, j in enumerate(t):
        expected = 1 if i <= alpha else d-i
        check(hits[abs(j)] == expected and not reads[abs(j)], "threshold routing")
    for j in w + list(decoded.values()):
        check(hits[j] and not reads[j], "uncovered decoder request")
    # Both signs request the same underlying proof, with its actual value.
    return sum(hits[abs(sign*j)] for sign in (-1, 1) for j in decoded.values())


def lower(k, alpha, children, prefixes, u, q):
    """Unfold below Q_alpha. Merge only the data leaves, irrespective of sign."""
    one = k+1
    edges = set()

    def edge(a, b):
        if a != one and b != one:
            edges.add(frozenset((a, b)))

    # The true minterm is the second path. The first path is U_0,...,U_alpha.
    path = [row[alpha >> (k-r)] for r, row in enumerate(prefixes)]
    check(children[q[alpha]] == (u[alpha], path[-1]), "anchor children")
    for j in [q[alpha]] + path[1:] + u[1:alpha+1]:
        check(len(children[j]) == 2, "missing child on a true conjunction")
        for c in children[j]:
            edge(j, abs(c))

    # Give copied prefix gates fresh names on each branch. The first
    # differing bit is its only data vertex. Gate Q_i is used just once.
    runs = [[] for _ in range(k+1)]
    for i in range(alpha):
        check(children[q[i]] == (prefixes[-1][i],), "false Q below the cut")
        branch = [u[i+1], q[i]]
        j = q[i]
        while j in children:
            check(len(children[j]) == 1, "failed prefix branches")
            j = abs(children[j][0])
            node = (i, j) if j in children else j
            edge(branch[-1], node)
            branch.append(node)
        check(j == k+1-(alpha ^ i).bit_length(), "first differing bit")
        runs[j].append((i, branch))

    # Main bags follow both paths in bit order. Each failed prefix hangs
    # from one main bag. Check edge coverage and the running intersection
    # property as the tree of bags is built in parent-before-child order.
    seen, covered = set(), set()

    def add(parent, *nodes):
        bag = set(nodes) - {one}
        check(len(bag) <= 4, "width above three")
        check(bag & seen <= parent, "disconnected bags of one vertex")
        seen.update(bag)
        covered.update(map(frozenset, combinations(bag, 2)))
        return bag

    main, cursor = set(), 0
    for bit in range(1, k+1):
        check(len(runs[bit]) == alpha & (1 << (k-bit)), "run length")
        main = add(main, u[cursor], path[bit-1], path[bit], bit)
        for i, branch in runs[bit]:
            check(cursor == i, "noncontiguous or unordered run")
            main = add(main, u[i], u[i+1], path[bit], bit)
            side = main
            for a, b in zip(branch, branch[1:]):
                side = add(side, a, b, bit)
            cursor += 1
    check(cursor == alpha, "incomplete U path")
    add(main, u[alpha], path[-1], q[alpha])
    check(edges <= covered, "uncovered lower edge")
    check(set(range(1, k+1)) <= seen, "missing data")


def check_length(k):
    gates, prefixes, u, q, t, w, decoded = circuit(k)
    hits = 0
    for alpha in range(1 << k):
        values, children = evaluate(k, gates, alpha)
        for i in range(len(t)):
            check(values[t[i]] == values[u[i]] == int(i <= alpha), "threshold")
        for i in range(len(q)):
            check(values[q[i]] == values[w[i]] == int(i == alpha), "indicator")
        for bit, j in decoded.items():
            for sign in (-1, 1):
                check(values[sign*j] == values[sign*bit], "decoded literal")
        hits += upper(k, alpha, children, u, q, t, w, decoded)
        lower(k, alpha, children, prefixes, u, q)
    return hits


if __name__ == "__main__":
    total = sum(check_length(k) for k in range(1, 9))
    print(f'Thresholds: 510 words, {total} visits in total to the selected gates.')
    print('All signed requests pass. Lower proof decompositions have width at most three.')
