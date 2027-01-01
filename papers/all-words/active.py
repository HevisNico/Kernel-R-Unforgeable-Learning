#!/usr/bin/env python3
"""Finite checks for cutting active proofs and certifying child slots.

Run with Python 3.10+ and the standard library. Input and gate names start
at one. A negative wire complements its source. We test both output claims.
The examples check the mask construction, not the asymptotic bound.
"""

from collections import Counter
from itertools import product


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def subsets(names):
    for flags in product((False, True), repeat=len(names)):
        yield tuple(j for j, keep in zip(names, flags) if keep)


def read(values, wire):
    return values[abs(wire)] ^ int(wire < 0)


def evaluate(n, gates, word, claims):
    values = {i+1: (word >> i) & 1 for i in range(n)}
    for j, (op, a, b) in gates.items():
        left, right = read(values, a), read(values, b)
        actual = left & right if op == "and" else left | right
        values[j] = claims.get(j, actual)
    return values


def proofs(gates, values, j):
    """Unfold independently at every occurrence, even of the same gate."""
    if j not in gates:
        yield j, ()
        return
    op, a, b = gates[j]
    wires = (a, b)
    if (op, values[j]) in (("and", 1), ("or", 0)):
        choices = [(0, 1)]
    else:
        choices = [(i,) for i in (0, 1) if read(values, wires[i]) == values[j]]
    for slots in choices:
        children = [proofs(gates, values, abs(wires[i])) for i in slots]
        for subtrees in product(*children):
            yield j, tuple(zip(slots, subtrees))


def graph(tree, shared):
    """Merge equal data names. Optionally merge identical subproofs."""
    names, edges, known = {}, {}, {}

    def visit(node):
        j, children = node
        merge = not children or j in shared
        if merge and node in known:
            return known[node]
        v = len(names)
        names[v] = j
        if merge:
            known[node] = v
        edges[v] = tuple((i, visit(child)) for i, child in children)
        return v

    visit(tree)
    return names, edges


def components(names, edges, cut, fixed):
    """Delete every occurrence by original name. Return data masks."""
    adj = {v: set() for v, j in names.items()
           if j not in cut and not (fixed & (1 << (j-1)))}
    for v in adj:
        for _, u in edges[v]:
            if u in adj:
                adj[v].add(u)
                adj[u].add(v)
    support = {}
    for start in adj:
        if start in support:
            continue
        todo, seen, bits = [start], set(), 0
        while todo:
            v = todo.pop()
            if v in seen:
                continue
            seen.add(v)
            todo.extend(adj[v] - seen)
            if not edges[v]:
                bits |= 1 << (names[v]-1)
        support.update(dict.fromkeys(seen, bits))
    return support


def slot_tables(n, gates, cut, claims):
    """Store the matching signed child slots on every complete word."""
    tables = []
    for word in range(1 << n):
        frozen = evaluate(n, gates, word, claims)
        mask = 0
        for p, j in enumerate(cut):
            for i, wire in enumerate(gates[j][1:]):
                if read(frozen, wire) == claims[j]:
                    mask |= 1 << (2*p+i)
        tables.append(mask)
    return tables


def forced_slots(tables, word):
    """Intersect over all completions of each restriction of word."""
    masks = []
    for bits in range(len(tables)):
        match = tables[word]
        for other, slots in enumerate(tables):
            if not ((other ^ word) & bits):
                match &= slots
        masks.append(match)
    return masks


def accepts(mask, gates, cut, claims):
    for p, j in enumerate(cut):
        pair = (mask >> (2*p)) & 3
        both = claims[j] == int(gates[j][0] == "and")
        if not pair or (both and pair != 3):
            return False
    return True


def check_soundness(n, gates, cut, values, stats):
    for guess in product((0, 1), repeat=len(cut)):
        claims = dict(zip(cut, guess))
        tables = slot_tables(n, gates, cut, claims)
        for word, actual in enumerate(values):
            correct = all(actual[j] == claims[j] for j in cut)
            forced = forced_slots(tables, word)
            for fixed in range(1 << n):
                # First test each recorded data bit once. Of all possible
                # initial records, just this one reaches the mask states.
                tests = [1 << i for i in range(n) if fixed & (1 << i)]
                entries = [v for v in range(1 << n) if not v & ~fixed
                           and all((v & i) == (word & i) for i in tests)]
                check(entries == [word & fixed], "incorrect initial record")
                # Consistent tests may overlap later. Taking all of them,
                # skipping steps without growth, reaches the largest mask.
                largest = 0
                for k in range(n+1):
                    for bits in range(1 << n):
                        if not (bits & fixed) and bits.bit_count() == k:
                            largest |= forced[fixed | bits]
                    ok = accepts(largest, gates, cut, claims)
                    check(not ok or correct, "accepted a false gate claim")
                    stats["negative"] += int(not correct)
                    stats["sound"] += 1
                check(ok == correct, "full data did not certify the claims")


def check_walk(gates, cut, claims, forced, fixed, names, edges, stats):
    support = components(names, edges, cut, fixed)
    # One representative per name suffices. Check every possible choice.
    for v, j in names.items():
        if j in cut:
            for i, u in edges[v]:
                slots = forced[fixed | support.get(u, 0)]
                check(slots & (1 << (2*cut.index(j)+i)), "missing child slot")
    used, mask = fixed, 0
    for bits in sorted(set(support.values()) | {0}):
        check(not (bits & used), "repeated data test")
        new = mask | forced[fixed | bits]
        if new != mask:
            used |= bits
            mask = new
    check(accepts(mask, gates, cut, claims), "incomplete read-once path")
    # The same path works for every larger bound on partial assignment size.
    k = max((b.bit_count() for b in support.values()), default=0)
    stats["small"] += int(k <= 1 and not fixed)
    stats["walks"] += 1


def check_circuit(n, gates, stats):
    root = max(gates)
    values = [evaluate(n, gates, x, {}) for x in range(1 << n)]
    for others in subsets(tuple(gates)[:-1]):
        cut = others + (root,)
        check_soundness(n, gates, cut, values, stats)
    for word, actual in enumerate(values):
        for tree in proofs(gates, actual, root):
            expanded, _ = graph(tree, ())
            merged, _ = graph(tree, gates)
            repeated = tuple(j for j, count in Counter(expanded.values()).items()
                             if j in gates and count > 1)
            for shared in subsets(repeated):
                names, edges = graph(tree, shared)
                stats["partial"] += int(len(merged) < len(names) < len(expanded))
                active = sorted(set(names.values()) & set(gates))
                for others in subsets(active[:-1]):
                    cut = others + (root,)
                    claims = {j: actual[j] for j in cut}
                    forced = forced_slots(slot_tables(n, gates, cut, claims), word)
                    for fixed in range(1 << n):
                        check_walk(gates, cut, claims, forced, fixed, names, edges, stats)


def check_overlap():
    # At 111 the two output slots require {1,2} and {2,3}. With k=2 the
    # only way to certify both rereads bit 2 unless it is fixed up front.
    gates = {4: ("and", 1, 2), 5: ("and", 2, 3), 6: ("and", 4, 5)}
    slots = forced_slots(slot_tables(3, gates, (6,), {6: 1}), 7)
    check(slots[:7] == [0, 0, 0, 1, 0, 0, 2], "overlapping obligations")
    check(slots[3] | slots[6] == 3, "repeated test should succeed")
    check(not any(slots[a] | slots[b] == 3 for a in range(7)
                  for b in range(7) if not a & b), "spurious read-once path")


if __name__ == "__main__":
    stats = Counter()
    check_overlap()
    check_circuit(3, {4: ("and", 1, 2), 5: ("and", 2, 3),
                      6: ("and", 4, 5)}, stats)
    check_circuit(3, {4: ("or", -1, 2), 5: ("and", 4, -3),
                      6: ("or", -5, -4), 7: ("and", 5, -6)}, stats)
    check_circuit(3, {4: ("and", 1, -2), 5: ("or", 4, -4),
                      6: ("and", 5, 5), 7: ("or", -6, 3)}, stats)
    check_circuit(4, {5: ("or", -1, 2), 6: ("and", 3, -4),
                      7: ("and", -5, 6), 8: ("and", 5, -6),
                      9: ("or", 7, 8)}, stats)
    check(stats["small"] and stats["partial"] and stats["negative"], "coverage")
    print(f'Masks: {stats["sound"]} soundness checks, {stats["negative"]} false claims.')
    print(f'Proofs: {stats["walks"]} read-once paths, {stats["partial"]} partially shared graphs.')
