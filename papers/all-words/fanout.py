#!/usr/bin/env python3
"""Finite checks for the full-cube gate elimination argument.

Run with Python 3.10+ and the standard library. The gate tests verify local
identities and charging on example graphs. They neither find minimum
circuits nor estimate the asymptotic complexity of membership.
"""

from collections import defaultdict
from itertools import permutations, product
from random import Random


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def check_completions():
    """Each fixed coordinate of a product leaves a bijection of the others."""
    group = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    index = {p: i for i, p in enumerate(group)}
    mul = [[index[tuple(p[j] for j in q)] for q in group] for p in group]
    symbols = set(range(60))
    check(len(group) == 60, "group order")
    count = 0
    for fixed in range(3):
        table = defaultdict(list)
        for word in product(range(60), repeat=3):
            a, b, c = word
            target = mul[mul[a][b]][c]
            table[target, word[fixed]].append((word[(fixed+1) % 3], word[(fixed+2) % 3]))
        check(len(table) == 60**2, "target or fixed value absent")
        for pairs in table.values():
            check(len(pairs) == 60, "wrong number of completions")
            x, y = zip(*pairs)
            check(set(x) == set(y) == symbols, "other projections must be bijections")
            # Two exclusions removing disjoint sets of 29 rows each.
            p, q = set(x[:29]), set(y[29:58])
            check(sum(a not in p and b not in q for a, b in pairs) == 2, "tight exclusion")
            count += 1
    print(f"A5 product completions: {count} bijections. Two disjoint exclusions of 29 leave 2.")


def check_cells():
    """Realize both values of every free port in one four-cell variable."""
    full = (1 << 60) - 1
    # The unattached variable lesson may be absent. At most one active
    # line is ever needed in a witness for a single free coordinate.
    def word(hole, line=None, symbol=None):
        background = 0 if hole is None else full ^ (1 << hole)
        cells = [background] * 4
        if line is not None:
            port = 1 << symbol
            check(not (port & background), "overlapping lessons")
            cells[line] |= port
        return cells

    nfree = nhelper = 0
    # Apart from the product calculation above the names of the symbols
    # are immaterial. Choose a canonical pin set of each allowed size.
    for size, pinned_cell, bit in product(range(30), range(4), range(2)):
        pins = (1 << size) - 1

        def verify(cells):
            check(cells[pinned_cell] & pins == bit * pins, "changed a pinned port")

        verify(word(size if bit else None))
        for line, label in product(range(4), range(size, 60)):
            verify(word(label if bit else None, line, label))
            nhelper += 1
        for line, label, wanted in product(range(4), range(60), range(2)):
            if line == pinned_cell and label < size:
                continue
            if bit == 0:
                cells = word(None, line, label) if wanted else word(None)
            elif wanted:
                cells = word(size + int(label == size))
            elif label < size:
                cells = word(label, pinned_cell, label)
            else:
                cells = word(label)
            verify(cells)
            check((cells[line] >> label) & 1 == wanted, "wrong free port")
            nfree += 1
    print(f"Four-cell witnesses: {nfree} free port values and {nhelper} helper cases.")


def check_gates():
    # A signed gate is a conjunction with independent signs on the two
    # incoming wires and the output. This also covers OR by De Morgan.
    bits = tuple(product(range(2), repeat=2))
    basis = {tuple(((x ^ i) & (y ^ j)) ^ k for x, y in bits)
             for i, j, k in product(range(2), repeat=3)}
    simple = basis | {tuple(i ^ pair[s] for pair in bits)
                      for s, i in bits} | {(0,)*4, (1,)*4}
    count = normalize = 0
    for h in basis:
        neutral = next(y for y in range(2) if h[y] != h[2+y])
        for context in product(range(2), repeat=2):
            # Other inputs fixed, a one-use input is visible only via h.
            # A constant-one row is excluded by isolation of acceptance.
            for y in range(2):
                answers = tuple(context[h[2*x+y]] for x in range(2))
                if answers == (1, 1):
                    continue
                moved = tuple(int(y == neutral) & context[h[2*x+neutral]] for x in range(2))
                check(moved == answers, "moving a neutral condition")
                normalize += 1
        for k in basis:
            for swap in range(2):
                output = []
                for x, y in bits:
                    u = h[2*x+y]
                    output.append(k[2*u+x if swap else 2*x+u])
                check(tuple(output) in simple, "two-gate simplification")
                count += 1
    print(f"Signed gates: {normalize} neutral-condition checks and {count} two-gate reductions.")


def check_charging():
    """Check all eligible topologies at three inputs and six gates."""
    n = 3
    targets = range(n, n+6)
    uses = [[] for _ in range(n+6)]

    def eligible(edges):
        g = n + len(edges)
        if g == targets.stop:
            if all(len(uses[x]) >= 2 for x in range(n)) and all(uses[n:-1]):
                yield edges
            return
        # Each remaining gate has two sockets. All but the last will
        # consume at least one of the later sockets themselves.
        remaining = targets.stop - g
        needed = [max(0, 2-len(uses[x])) for x in range(n)]
        needed += [int(not uses[x]) for x in range(n, g)]
        if sum(needed) > remaining + 1 or max(needed) > remaining:
            return
        for a in range(g):
            for b in range(a+1, g):
                uses[a].append(g)
                uses[b].append(g)
                yield from eligible(edges + [(a, b)])
                uses[b].pop()
                uses[a].pop()

    graphs = verified = shared = 0
    for edges in eligible([]):
        triples = []
        for x in range(n):
            h, *others = uses[x]
            options = [{h, k, t} for k in others for t in uses[h] if k != t]
            if not options:
                check(len(others) == 1 and uses[h] == others, "missed simplification")
                break
            triples.append(options)
        if len(triples) != n:
            continue
        graphs += 1
        shared += int(any(len(uses[g]) >= 2 for g in targets))
        for pick in product(*triples):
            for g, (a, b) in zip(targets, edges):
                cap = 4 - int(a < n) - int(b < n)
                check(sum(g in tri for tri in pick) <= cap, "charging bound")
            verified += 1
    check(shared > 0, "missing shared gates")
    print(f"Small DAGs: {graphs} eligible topologies ({shared} with shared gates), {verified} triple choices.")


def check_simultaneous():
    rng = Random(170)
    selected = 0
    trials = 40
    # Four candidate cells at four different variables. Each input has
    # two first-level gates. Pair their outputs in a random binary tree.
    n = 4 * 60
    for _ in range(trials):
        gates = []
        uses = [[] for _ in range(n)]

        def add(a, b):
            g = len(uses)
            gates.append((a, b, rng.randrange(2), rng.randrange(2), rng.randrange(2)))
            uses[a].append(g)
            uses[b].append(g)
            uses.append([])
            return g

        order = list(range(n))
        rng.shuffle(order)
        frontier = [add(x, order[i-1]) for i, x in enumerate(order)]
        while len(frontier) > 1:
            rng.shuffle(frontier)
            frontier = [add(a, b) for a, b in zip(frontier[::2], frontier[1::2])] + (
                frontier[-1:] if len(frontier) % 2 else [])
        candidate = {}
        for start in range(0, n, 60):
            by_value = [[], []]
            for x in range(start, start+60):
                h, k = uses[x]
                a, b, i, j, _out = gates[h-n]
                by_value[i if x == a else j].append((x, {h, k, uses[h][0]}))
            value = int(len(by_value[1]) > len(by_value[0]))
            for x, triple in by_value[value][:29]:
                candidate[x] = (value, triple)

        check(len(candidate) == 4*29, "candidate count")
        claimed = set()
        values = [None] * n
        for x, (value, triple) in candidate.items():
            overlap = sum(bool(triple & other) for _, other in candidate.values()) - 1
            check(overlap <= 7, "too many conflicts")
            if triple.isdisjoint(claimed):
                claimed.update(triple)
                values[x] = value
        r = sum(v is not None for v in values)
        check(8*r >= len(candidate) and len(claimed) == 3*r, "packing size")
        eliminated = set()
        for g, (a, b, i, j, out) in enumerate(gates, start=n):
            left, right = values[a], values[b]
            if left is not None or right is not None:
                eliminated.add(g)
            if left == i or right == j:
                values.append(out)
            elif left is not None and right is not None:
                values.append(1 ^ out)
            else:
                values.append(None)
        check(claimed <= eliminated, "a charged gate was not eliminated")
        selected += r
    print(f"Simultaneous restrictions: {trials} signed DAGs, {selected} disjoint triples in total.")


if __name__ == "__main__":
    check_completions()
    check_cells()
    check_gates()
    check_charging()
    check_simultaneous()
