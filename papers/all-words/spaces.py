#!/usr/bin/env python3
"""Check the prefix profile and recover blocks from small binary spaces."""

from collections import Counter
from itertools import combinations
from math import comb, factorial

from active import check, evaluate, read
from frozen import basis, violations
from pivots import pairings


def count(k, r):
    return factorial(2*k*r) // (factorial(r)**(2*k) * factorial(2*k))


def profile():
    tests = 0
    for r in range(2, 9):
        for h in range(1, 21):
            p = [count(k, r) for k in range(h+1)]
            ratios = []
            for k in range(1, h+1):
                pairs = comb(2*k*r, r)*comb(2*k*r-r, r)//2
                lam, rem = divmod(p[k], p[k-1])
                check(not rem and lam*comb(2*k, 2) == pairs, "pair count")
                ratios.append(lam)
            check(ratios == sorted(ratios), "nonmonotone")
            for x in [1, *ratios, ratios[-1]+1]:
                a = min(p[k] * x**(h-k) for k in range(h+1))
                b = 1
                for lam in ratios:
                    b *= min(lam, x)
                check(a == b, "prefix minimum")
                tests += 1
    print(f"Prefix counts: {tests} exact product identities.")


def rank(vectors):
    pivots = {}
    for value in vectors:
        while value:
            lead = value.bit_length()
            if lead not in pivots:
                pivots[lead] = value
                break
            value ^= pivots[lead]
    return len(pivots)


def blocks(h, excess, partial):
    # Consecutive pairs of rows are the original classes. Columns can
    # touch two classes, with optional partial intersection in either.
    d = h+excess
    n = 4*h
    universe = (1 << n) - 1
    options = (1, 2, 3) if partial else (3,)
    singles = [(j, v << (2*j)) for j in range(2*h) for v in options]
    columns = [v for j, v in singles]
    columns += [v | w for (j, v), (k, w) in combinations(singles, 2) if j != k]
    ok = 0
    smallest = h
    for selected in combinations(columns, d):
        covered = 0
        for column in selected:
            covered |= column
        if covered != universe or rank(selected) != d:
            continue
        # The new generators need not obey the two-class support condition.
        mixed = [v ^ selected[-1] for v in selected[:-1]] + [selected[-1]]
        rows = [sum(((v >> i) & 1) << j for j, v in enumerate(mixed)) for i in range(n)]
        multiplicities = Counter(rows)
        check(0 not in multiplicities and max(multiplicities.values()) <= 4, "row size")
        full = [v for v, size in multiplicities.items() if size == 4]
        check(len(full) >= h-3*excess, "stability")
        for value in full:
            support = sum(1 << i for i, v in enumerate(rows) if v == value)
            check(support in selected, "missing indicator")
            check(all(((support >> i) & 3) in (0, 3) for i in range(0, n, 2)),
                  "class split")
        tail = [row for row in rows if row not in full]
        check(rank(tail) == d-len(full), "residual dimension")
        smallest = min(smallest, len(full))
        ok += 1
    check(ok and smallest == max(0, h-3*excess), "minimum not attained")
    return ok



def selector(groups, pool, k):
    """Actual gates for the sparse and dense examples, on one proof."""
    gates = {}
    n = sum(map(len, groups))

    def add(op, a, b):
        j = n+len(gates)+1
        gates[j] = op, a, b
        return j

    def fold(op, wires):
        first, *rest = wires
        for other in rest:
            first = add(op, first, other)
        return first

    a = [fold("and", [-i for i in g]) for g in groups]
    block = {i: j for j, g in enumerate(groups) for i in g}
    copies, offers, signals = {}, [], []
    for bit in range(k.bit_length()):
        terms = []
        for i in pool:
            gate = a[block[i]]
            copy = copies[i, bit] = add(*gates[gate])
            offers.append(add("or", gate, copy))
            terms.append(add("and", i, copy))
        signals.append(fold("or", terms))
    tests = []
    for j in range(1, k+1):
        inputs = [g if j >> bit & 1 else -g for bit, g in enumerate(signals)]
        tests.append(fold("and", inputs if len(inputs) > 1 else inputs*2))
    t = fold("and", a+offers+[-g for g in tests])
    out, *tail = [add("and", -t, add("or", i, t)) for i in range(1, n+1)]
    for bit in tail:
        out = add("or", add("and", out, -bit), add("and", -out, bit))
    return n, gates, a, copies, tests, t, out


def selectors(dense):
    # With r = 1, every part of the variable pool has two rows.
    pool = tuple(range(1, 9))
    groups = [pool] if dense else [(i, i+8) for i in pool] + [
        (i, i+1) for i in range(17, 33, 2)]
    n, gates, a, copies, tests, t, out = selector(groups, pool, 4)
    v = evaluate(n, gates, 0, {})
    flips = [1 << i for i in range(n)]
    actual = {f: evaluate(n, gates, f, {}) for f in flips}
    check(v[t] and not v[out] and all(actual[f][out] for f in flips), "sensitivity")
    if dense:
        for w in range(1 << n):
            check(evaluate(n, gates, w, {})[out] == w.bit_count() % 2, "parity")

    # Choose the copy in each offer, keeping the very same proof throughout.
    seen, pending = set(), [out]
    while pending:
        j = pending.pop()
        if j in seen or j not in gates:
            continue
        seen.add(j)
        op, left, right = gates[j]
        if (op, v[j]) in (("and", 1), ("or", 0)):
            pending.extend([abs(left), abs(right)])
        else:
            pending.append(next(abs(g) for g in (right, left) if read(v, g) == v[j]))
    check(set(a+tests+list(copies.values())) <= seen, "missing proof gates")
    spaces = set()
    for parts in pairings(pool):
        label = {i: j for j, pair in enumerate(parts, 1) for i in pair}
        chosen = [g for (i, bit), g in copies.items() if label[i] >> bit & 1]
        cut = sorted(a+tests+chosen+[out])
        claims = {g: v[g] for g in cut}
        frozen = {f: evaluate(n, gates, f, claims) for f in flips}
        b = violations(gates, claims, frozen, flips)
        live = {g: [actual[f][g]-v[g] for f in flips] for g in cut}
        check(not any(b[out]), "output")
        for j, g in enumerate(tests):
            check(b[g] == [int(i in parts[j]) for i in range(1, n+1)], "code")
        pivots = {next(g for g in cut if live[g][i]) for i in range(n)}
        check(pivots == set(a), "unexpected pivot")
        check(max(map(sum, b.values())) == (n if dense else 2), "column weight")
        for prime in (2, 3):
            check(len(basis(live, cut, prime)) == len(groups), "live dimension")
            check(len(basis(b, cut, prime)) == (4 if dense else 20), "frozen dimension")
        basis_names = basis(b, cut, 2)
        check(sum(sum(b[g]) for g in basis_names) - n == (6 if dense else 8),
              "pivot basis excess")
        # In the sparse case the other coordinates force the original
        # generators to have coefficient zero on any vector supported in I.
        if not dense:
            check(rank([sum(z << i for i, z in enumerate(b[g][8:])) for g in a])
                  == len(a), "pool restriction")
        # Canonical binary subspace on the pool, independent of generator order.
        span = {0}
        for g in tests:
            mask = sum(z << i for i, z in enumerate(b[g]))
            span |= {z ^ mask for z in span}
        spaces.add(frozenset(span))
    check(len(spaces) == 105, "ambiguous pairing")
    return len(spaces)

def main():
    profile()
    print(f"Selectors: {selectors(False)} sparse and {selectors(True)} dense-pivot spaces.")
    # Enumerate every perfect matching on eight labelled positions.
    all_pairs = list(pairings(tuple(range(8))))
    check(len(all_pairs) == count(2, 2), "partition count")
    splits = sum(all((a < 4) == (b < 4) for a, b in p) for p in all_pairs)
    check(splits == (comb(4, 2)//2)**2, "frozen bound")
    floor = blocks(2, 0, True)
    near = blocks(2, 1, True) + blocks(4, 1, False)
    print(f"Frozen spaces: {floor} bases at the floor, {near} one above, "
          f"{splits} splits among {len(all_pairs)} partitions.")


if __name__ == "__main__":
    main()
