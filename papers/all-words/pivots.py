#!/usr/bin/env python3
"""Check first changes and sublists on proofs with sharing. Python 3.10+."""

from collections import Counter

from active import check, evaluate, graph, proofs, read, subsets
from frozen import basis, violations


def pairings(items):
    if not items:
        yield ()
        return
    for j in items[1:]:
        rest = tuple(i for i in items if i not in (items[0], j))
        for pairs in pairings(rest):
            yield ((items[0], j),) + pairs


def partition(names, edges, deleted, labels, omit):
    """Components after identification, calculated by union-find."""
    parent = {}

    def representative(node):
        while parent[node] != node:
            node = parent[node]
        return node

    vertices = {}
    for v, j in names.items():
        if j in deleted or (j in labels and labels[j] == omit):
            continue
        key = ("data", labels[j]) if j in labels else ("occurrence", v)
        vertices[v] = key
        parent[key] = key
    for v in vertices:
        for _, u in edges[v]:
            if u in vertices:
                parent[representative(vertices[v])] = representative(vertices[u])
    return {i: representative(("data", j)) for i, j in labels.items() if j != omit}


def pivots(gates, actual, word, flips, cut, stats):
    claims = {j: actual[word][j] for j in cut}
    frozen = {w: evaluate(6, gates, w, claims) for w in flips}
    b = violations(gates, claims, frozen, flips)
    diff = {j: [actual[w][j] ^ claims[j] for w in flips] for j in cut}
    hits = {j: {i for i in range(1, 7) if diff[j][i-1]} for j in cut}
    seen, groups, pieces = set(), {}, []
    for j in cut:
        group = hits[j] - seen
        if not group:
            continue
        groups[j] = group
        seen |= group
        op, left, _ = gates[j]
        both = (op, claims[j]) in (("and", 1), ("or", 0))
        changed = {i for i in group
                   if read(actual[word], left) != read(actual[flips[i-1]], left)}
        if both:
            pieces.extend([changed, group - changed])
        else:
            pieces.append(group)
            stats["one child"] += 1
        for i in group:
            for h in cut:
                if h <= j:
                    check(b[h][i-1] == diff[h][i-1] == int(h == j), "minor")
    check(len(seen) == 6, "uncovered position")
    for p in (2, 3):
        for matrix in (b, diff):
            check(len(basis(matrix, cut, p)) >= len(groups), "rank")
            stats["ranks"] += 1
    for sub in subsets(tuple(groups)):
        chosen = set().union(*(groups[j] for j in sub))
        visited = set()
        for j in sub:
            envelope = hits[j] - visited
            stats["strict"] += int(bool(envelope - groups[j]))
            check(groups[j] == envelope & chosen, "sublist decoding")
            visited |= hits[j]
        stats["sublists"] += 1
    return pieces


def run(complement, stats):
    # Shared gates and a choice at the root between different justifications.
    gates = {7: ("and", 1, 2), 8: ("and", 3, 4), 9: ("and", 5, 6),
             10: ("and", 7, 8), 11: ("and", 8, 9), 12: ("and", 10, 11),
             13: ("and", 7, 11), 14: ("or", 12, 13)}
    if complement:
        # Complement even-numbered nodes, correcting wire signs.
        def sign(i):
            return -1 if i % 2 == 0 else 1

        gates = {j: (op if sign(j) == 1 else {"and": "or", "or": "and"}[op],
                     sign(j)*sign(l)*l, sign(j)*sign(r)*r)
                 for j, (op, l, r) in gates.items()}
    word = 21 if complement else 63
    flips = [word ^ (1 << i) for i in range(6)]
    actual = {w: evaluate(6, gates, w, {}) for w in [word] + flips}
    check(all(actual[w][14] != actual[word][14] for w in flips), "sensitivity")
    tests = []
    for pairs in pairings(tuple(range(1, 7))):
        tests.append({i: j for j, pair in enumerate(pairs) for i in pair})
    for tree in proofs(gates, actual[word], 14):
        for shared in ((), gates):
            names, edges = graph(tree, shared)
            active = sorted(set(names.values()) & set(gates))
            for selected in subsets(active[:-1]):
                cut = selected + (14,)
                pieces = pivots(gates, actual, word, flips, cut, stats)
                for labels in tests:
                    for omitted in (None, 0, 1, 2):
                        cc = partition(names, edges, cut, labels, omitted)
                        for part in pieces:
                            check(len({cc[i] for i in part if i in cc}) <= 1, "piece split")
                        isolated = len(set(cc.values())) == len(set(labels.values())-{omitted})
                        stats["isolated"] += int(isolated)
                        stats["groupings"] += 1
                stats["cuts"] += 1


if __name__ == "__main__":
    counts = Counter()
    for flag in (False, True):
        run(flag, counts)
    check(counts["strict"] and counts["one child"], "missing case")
    check(0 < counts["isolated"] < counts["groupings"], "nontrivial cuts")
    print(f'{counts["cuts"]} cuts, {counts["ranks"]} ranks, {counts["sublists"]} sublists.')
    print(f'{counts["groupings"]} grouped cuts, {counts["isolated"]} with separate labels.')
