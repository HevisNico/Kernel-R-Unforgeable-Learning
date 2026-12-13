"""Recognize private clause selectors directly in a public M2 incidence table.

All successful reductions preserve exactly the set of possible marked bits.
An unrecognized table is returned to the parity solver without any changes.
"""
from collections import Counter


def triples(n, rows):
    """Contract exact-one rows of length one and two, keeping both polarities.

    Encoded literal 2*i+b means variable i XOR b. Variable 0 is constant
    zero. Always keep the lower representative, so a free mark remains 1.
    """
    parent = [i << 1 for i in range(n + 1)]

    def root(x):
        i, sign = x >> 1, x & 1
        path = []
        while parent[i] != i << 1:
            path.append((i, sign))
            i, sign = parent[i] >> 1, sign ^ (parent[i] & 1)
        result = (i << 1) ^ sign
        for j, prefix in path:
            parent[j] = result ^ prefix
        return result

    def equate(a, b):
        a, b = sorted((root(a), root(b)))
        if a >> 1 == b >> 1:
            return a == b
        parent[b >> 1] = a ^ (b & 1)
        return True

    if any(len(row) > 3 for row in rows):
        return None
    pending = [tuple(i << 1 for i in row) for row in rows]
    while True:
        keep = []
        for row in pending:
            row = tuple(x for x in map(root, row) if x)
            if not row:
                return None
            if len(row) == 1:
                if not equate(row[0], 1):
                    return None
            elif len(row) == 2:
                if not equate(row[0], row[1] ^ 1):
                    return None
            elif 1 in row:
                if row.count(1) > 1 or any(not equate(x, 0) for x in row if x != 1):
                    return None
            else:
                keep.append(row)
        if len(keep) == len(pending):
            break
        pending = keep
    if root(2) != 2 or any(len({x >> 1 for x in row}) != 3 for row in keep):
        return None
    return [tuple(-(x >> 1) if x & 1 else x >> 1 for x in row) for row in keep]


def project(n, rows, *, keep_ids=False):
    """Return a CNF with mark 1 or None. Keep writer IDs for certificates if requested."""
    table = triples(n, rows)
    if table is None:
        return None
    degree = Counter(abs(x) for row in table for x in row)
    centers, edges = [], []
    for row in table:
        private = next((x for x in row if abs(x) != 1 and degree[abs(x)] == 1), None)
        if private is None:
            centers.append(row)
        else:
            # One private literal can supply any missing unit of demand.
            edges.append(tuple(x for x in row if x != private))
    leaves = {}
    for j, (x, y) in enumerate(edges):
        for v, other in ((x, y), (y, x)):
            if abs(v) != 1 and degree[abs(v)] == 2:
                leaves[v] = j, other
    used, clauses = set(), []
    for center in centers:
        clause = []
        for v in center:
            if v not in leaves:
                return None
            j, other = leaves[v]
            if j in used:
                return None
            used.add(j)
            clause.append(-other)
        clauses.append(tuple(clause))
    for j, (x, y) in enumerate(edges):
        if j not in used:
            clauses.append((-x, -y))
    if keep_ids:
        return clauses
    names = {1: 1}
    def compact(x):
        new = names.setdefault(abs(x), len(names) + 1)
        return new if x > 0 else -new
    return [tuple(map(compact, c)) for c in clauses]
