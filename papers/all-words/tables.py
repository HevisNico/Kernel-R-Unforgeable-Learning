#!/usr/bin/env python3
"""Finite checks for the table correlations and formula restrictions.

Run with Python 3.10+ and the standard library. The tensor checks use
unnormalized integers and clear all denominators. The formula checks
use truth tables, with a separate input for every occurrence and hole.
Neither test estimates an asymptotic probability.
"""

from collections import Counter
from itertools import product
from math import prod


def check(ok, where):
    if not ok:
        raise AssertionError(where)


def squared_norm(v):
    return sum(x*x for x in v)


def contractions(m, r):
    addresses = tuple(product(range(m), repeat=r))
    signs = tuple(product((-1, 1), repeat=m))
    contexts = comparisons = 0

    def visit(a, prefix, large):
        nonlocal contexts, comparisons
        if len(prefix) == r:
            direct = sum(bit * prod(row[i] for row, i in zip(prefix, address))
                         for bit, address in zip(original, addresses))
            check(a == (direct,), "direct correlation")
            if abs(direct) * 2**r >= m**r:
                check(2*large >= r, "too few ratios at least one quarter")
            comparisons += 1
            return

        width = len(a) // m
        slices = tuple(a[i:i+width] for i in range(0, len(a), width))
        norm = squared_norm(a)
        total = 0
        results = {}
        for row in signs:
            b = tuple(sum(s*x for s, x in zip(row, col)) for col in zip(*slices))
            results[row] = b
            after = squared_norm(b)
            check(after <= m*norm, "normalized contraction increased the norm")
            total += after
            # The squared norm ratio is after / (m*norm), zero after extinction.
            big = norm > 0 and 16*after >= m*norm
            visit(b, prefix+(row,), large+big)
        check(total == len(signs)*norm, "conditional second moment")
        for row, b in results.items():
            for i, sign in enumerate(row):
                if sign == 1:
                    other = results[row[:i]+(-1,)+row[i+1:]]
                    difference = squared_norm(x-y for x, y in zip(b, other))
                    check(difference == 4*squared_norm(slices[i]), "single sign flip")
        contexts += 1

    for alphabet in ((0, 1), (-1, 1)):
        for original in product(alphabet, repeat=m**r):
            visit(original, (), 0)
    print(f"Tables M={m}, r={r}. Checked {contexts} conditional moments "
          f"and {comparisons} direct correlations.")


def trees(n, start=0):
    """All ordered binary AND/OR formulas on n consecutive leaf positions."""
    if n == 1:
        yield start
        return
    for i in range(1, n):
        for left, right, op in product(trees(i, start), trees(n-i, start+i), "&|"):
            yield op, left, right


def leaves(g):
    if isinstance(g, int):
        return [g]
    return leaves(g[1]) + leaves(g[2])


def pieces(tree, threshold):
    """Negative labels refer to pieces already cut out below this one."""
    out = []

    def cut(g):
        if isinstance(g, int):
            count = 1
        else:
            left, a = cut(g[1])
            right, b = cut(g[2])
            g, count = (g[0], left, right), a+b
        if count < threshold:
            return g, count
        check(count <= 2*threshold, "piece too large")
        out.append(g)
        return -len(out), 0

    root, _ = cut(tree)
    return out+[root]


def gate(op, x, y):
    return x & y if op == "&" else x | y


def check_piece(g):
    labels = leaves(g)
    n = len(labels)
    holes = [i for i in labels if i < 0]
    full = (1 << (1 << n)) - 1
    values = {i: sum(1 << x for x in range(1 << n) if (x >> j) & 1)
              for j, i in enumerate(labels)}
    pure = []
    used = []

    def direct(t):
        if isinstance(t, int):
            return values[t]
        return gate(t[0], direct(t[1]), direct(t[2]))

    def marked(t):
        return any(i < 0 for i in leaves(t))

    def skeleton(t):
        if isinstance(t, int):
            used.append(t)
            return values[t]
        if marked(t[1]) and marked(t[2]):
            return gate(t[0], skeleton(t[1]), skeleton(t[2]))
        chain = []
        while not isinstance(t, int):
            op, child, side = t
            if marked(child) and marked(side):
                break
            if marked(side):
                child, side = side, child
            chain.append((op, side))
            t = child
        low, high = 0, full
        inputs = []
        for op, side in reversed(chain):
            inputs.extend(leaves(side))
            v = direct(side)
            low, high = gate(op, low, v), gate(op, high, v)
        check(low & ~high == 0, "chain not monotone in its hole")
        pure.extend([inputs, inputs])
        return low | (skeleton(t) & high)

    if holes:
        check(skeleton(g) == direct(g), "chain replacement changed a value")
        check(Counter(used) == Counter(holes), "hole lost or duplicated")
    else:
        pure.append(labels)
    counts = Counter(i for part in pure for i in part)
    check(set(counts) == {i for i in labels if i >= 0}, "pure inputs")
    check(all(v <= 2 for v in counts.values()), "ordinary occurrence duplicated twice")
    check(len(pure) <= max(1, 4*len(holes)), "too many pure formulas")


def decomposition():
    formulas = partitions = tested = 0
    for n in range(1, 7):
        for tree in trees(n):
            formulas += 1
            for threshold in range(1, n+2):
                parts = pieces(tree, threshold)
                check((len(parts)-1)*threshold <= n, "too many pieces")
                labels = [i for part in parts for i in leaves(part)]
                check(sorted(labels) == list(range(1-len(parts), n)), "cut labels")
                for part in parts:
                    check_piece(part)
                    tested += 1
                partitions += 1
    print(f"Monotone chains. Checked {formulas} formulas, "
          f"{partitions} partitions and {tested} pieces.")


if __name__ == "__main__":
    contractions(2, 2)
    contractions(2, 3)
    contractions(3, 2)
    decomposition()
