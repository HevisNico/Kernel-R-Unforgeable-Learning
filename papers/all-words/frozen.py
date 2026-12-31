#!/usr/bin/env python3
"""Finite checks for frozen gate equations and successive negative sets.

Run with Python 3.10+ and the local active.py. Test both output values,
all words in each auxiliary slice and every cut of each example proof.
"""

from collections import Counter

from active import check, components, evaluate, graph, proofs, read, subsets


def basis(columns, order, prime):
    """Return original column names by exact elimination modulo prime."""
    pivots, selected = {}, []
    for j in order:
        v = list(columns[j])
        for i, row in pivots.items():
            v = [(a - v[i]*b) % prime for a, b in zip(v, row)]
        if any(v):
            i = next(i for i, a in enumerate(v) if a)
            scale = pow(v[i], -1, prime)
            pivots[i] = [a*scale % prime for a in v]
            selected.append(j)
    return tuple(selected)


def violations(gates, claims, frozen, negatives):
    """Recompute each recorded gate from its two frozen incoming wires."""
    columns = {}
    for j, guess in claims.items():
        op, a, b = gates[j]
        combine = min if op == "and" else max
        columns[j] = [combine(read(frozen[w], a), read(frozen[w], b)) ^ guess
                      for w in negatives]
    return columns


def check_bases(columns, cut, negatives, stats):
    def covers(names):
        return all(any(columns[j][i] for j in names) for i in range(len(negatives)))

    check(covers(cut), "zero negative row")
    ranks = []
    for prime in (2, 3):
        left = basis(columns, cut, prime)
        right = basis(columns, reversed(cut), prime)
        check(len(left) == len(right), "order changed rank")
        for chosen in (left, right):
            check(covers(chosen), "basis missed a negative")
            stats["bases"] += 1
        stats["different bases"] += int(set(left) != set(right))
        ranks.append(len(left))
    stats["different ranks"] += int(ranks[0] != ranks[1])
    return min(ranks)


def greedy(actual, claims, negatives, columns, rank, stats):
    """Retain a name only when it eliminates a remaining negative."""
    remaining = set(negatives)
    before, witnesses = {}, {}
    for j, guess in claims.items():
        if not remaining:
            break
        disagree = {w for w in remaining if actual[w][j] != guess}
        if disagree:
            before[j] = remaining.copy()
            witnesses[j] = min(disagree)
            remaining -= disagree
        else:
            stats["skips"] += 1
    check(not remaining, "negative survived the output")
    check(len(witnesses) <= rank, "too many pivots")

    # Row i agrees at each earlier true gate, then differs at its pivot.
    # The same triangular minor survives freezing all names, even skipped ones.
    for i, (pivot, w) in enumerate(witnesses.items()):
        row = negatives.index(w)
        for h, j in enumerate(witnesses):
            if h <= i:
                check((actual[w][j] ^ claims[j]) == int(h == i), "true pivot")
                check(columns[j][row] == int(h == i), "frozen pivot")
    stats["pivots"] += len(witnesses)
    return before


def recover(actual, policy, negatives, answers):
    """Replay the fixed-list policy with only the split answers disclosed."""
    remaining, recovered = set(negatives), []
    for j in policy:
        if len(recovered) == len(answers):
            break
        if len({actual[w][j] for w in remaining}) > 1:
            answer = answers[len(recovered)]
            remaining = {w for w in remaining if actual[w][j] == answer}
            recovered.append(j)
    return tuple(recovered), remaining


def terminal_mark(x, claims, before, names, edges, support, actual, stats):
    """The two child components together must exclude every survivor."""
    *splits, last = before
    answers = [claims[j] for j in splits]
    policy = tuple(claims)
    recovered, surviving = recover(actual, policy, before[next(iter(before))], answers)
    check(recovered == tuple(splits), "incorrect reconstructed split positions")
    check(surviving == before[last], "incorrect survivors at the last split")
    stats["zero splits" if not splits else "with splits"] += 1
    for v in names:
        if names[v] != last:
            continue
        masks = {support.get(child, 0) for _, child in edges[v]} - {0}
        union = 0
        for bits in masks:
            check(not (bits & union), "two distinct components overlap")
            union |= bits
        check(all((w ^ x) & union for w in surviving), "terminal mark failed")
        if len(masks) == 2 and all(any(not ((w ^ x) & bits) for w in surviving)
                                   for bits in masks):
            stats["merges needed"] += 1
        stats["terminal"] += 1


def certificates(gates, actual, frozen, x, claims, before, names, edges, fixed, stats):
    """Verify every occurrence, hence any choice of one per basis name."""
    support = components(names, edges, claims, fixed)
    terminal_mark(x, claims, before, names, edges, support, actual, stats)
    earlier = []
    for j, guess in claims.items():
        op, a, b = gates[j]
        for v in names:
            if names[v] != j:
                continue
            slots = {i for i, _ in edges[v]}
            both = (op, guess) in (("and", 1), ("or", 0))
            check(slots == {0, 1} if both else len(slots) == 1, "wrong local proof")
            for i, child in edges[v]:
                wire = (a, b)[i]
                bits = support.get(child, 0)
                for w in actual:
                    if (w ^ x) & bits:
                        continue
                    check(read(frozen[w], wire) == guess, "component failed after freezing")
                    if j not in before:
                        continue
                    agrees = all(actual[w][h] == claims[h] for h in earlier)
                    if w in before[j]:
                        check(agrees, "skipped gate was needed on a residual negative")
                    if agrees:
                        check(read(actual[w], wire) == guess, "conditional certificate")
                    elif read(actual[w], wire) != guess:
                        stats["needs prefix"] += 1
                stats["slots"] += 1
        earlier.append(j)


def check_circuit(n, gates, fixed, stats):
    root = max(gates)
    for x in range(1 << n):
        actual = {w: evaluate(n, gates, w, {}) for w in range(1 << n)
                  if not ((w ^ x) & fixed)}
        negatives = [w for w in actual if actual[w][root] != actual[x][root]]
        check(negatives, "constant slice")
        for tree in proofs(gates, actual[x], root):
            for shared in ((), gates):
                names, edges = graph(tree, shared)
                active = sorted(set(names.values()) & set(gates))
                for others in subsets(active[:-1]):
                    cut = others + (root,)
                    claims = {j: actual[x][j] for j in cut}
                    frozen = {w: evaluate(n, gates, w, claims) for w in actual}
                    columns = violations(gates, claims, frozen, negatives)
                    rank = check_bases(columns, cut, negatives, stats)
                    before = greedy(actual, claims, negatives, columns, rank, stats)
                    certificates(gates, actual, frozen, x, claims, before,
                                 names, edges, fixed, stats)
                    stats["records"] += 1


if __name__ == "__main__":
    stats = Counter()
    # At 00 the three tests (not x, not y, x equals y) give violation
    # columns whose sum vanishes only in characteristic two.
    check_circuit(2, {3: ("and", -1, -1), 4: ("or", -2, -2),
                      5: ("and", 1, 2), 6: ("and", -1, -2),
                      7: ("or", 5, 6), 8: ("and", 3, 4), 9: ("and", 8, 7)}, 0, stats)
    check_circuit(3, {4: ("or", -1, 2), 5: ("and", 4, -3),
                      6: ("or", -5, -4), 7: ("and", 5, -6)}, 0, stats)
    # Hold the last bit fixed when forming negative rows and components.
    check_circuit(4, {5: ("or", -1, 4), 6: ("and", 2, -3),
                      7: ("and", -5, 6), 8: ("and", 5, -6), 9: ("or", 7, 8)}, 8, stats)
    for key in ("different ranks", "different bases", "skips", "needs prefix",
                "zero splits", "with splits", "merges needed"):
        check(stats[key], "missing example: " + key)
    print(f'Frozen: {stats["records"]} proof cuts, {stats["bases"]} bases over F2 and F3, '
          f'{stats["different ranks"]} rank changes.')
    print(f'Residual: {stats["pivots"]} pivots, {stats["slots"]} child certificates.')
    print(f'Policy: {stats["zero splits"]} cases without splits, '
          f'{stats["with splits"]} with splits, {stats["terminal"]} final marks, '
          f'{stats["merges needed"]} requiring a merge.')
