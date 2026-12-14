"""An unconditional distribution for every M2 input with a blocked conflict."""
from collections import Counter
from itertools import combinations


def conflict_rows(record):
    alternatives = {v: [] for v in record.ports}
    for t in record.blocked:
        for v in t:
            alternatives[v].append(t)
    return {v: tuple(y) for v, y in alternatives.items() if len(y) == 2}


def with_defects(record, defects):
    """Find a repair with exactly the specified unsaturated conflict ports.

    The bit of an old writer indicates displacement. The bit of a blocked
    lesson indicates use. None serves as the fixed zero node.
    """
    alternatives = {v: [] for v in record.ports}
    for t in record.blocked:
        for v in t:
            alternatives[v].append(t)
    edges = {t: [] for t in record.order}
    edges[None] = []

    def parity(x, y, b):
        edges[x].append((y, b))
        edges[y].append((x, b))

    parity(record.last, None, 1)
    for w in record.writers:
        for v in w:
            row = alternatives[v]
            if v in defects:
                if len(row) != 2:
                    raise ValueError('Defect outside the conflict ports')
                for t in (w, *row):
                    parity(t, None, 0)
            elif len(row) == 2:
                parity(w, None, 1)
                parity(row[0], row[1], 1)
            else:
                parity(w, row[0] if row else None, 0)
    value = {}
    for root in (None, *record.order):
        if root in value:
            continue
        value[root] = 0
        stack = [root]
        while stack:
            t = stack.pop()
            for u, b in edges[t]:
                required = value[t] ^ b
                if u not in value:
                    value[u] = required
                    stack.append(u)
                elif value[u] != required:
                    return None
    return (frozenset(w for w in record.writers if not value[w]) |
            frozenset(t for t in record.blocked if value[t]))


def distribution(record, k=0):
    """Return integer weights on lesson indices, with power-of-two sum.

    Test subsets of at most k unsaturated conflict ports. Use constant k
    for polynomial time. In the fallback, give each port at least one of
    the next power of two equally likely tickets, then toss a fair coin.
    """
    rows = conflict_rows(record)
    if not rows or k < 0:
        raise ValueError('Expected a conflict and nonnegative k')
    index = {t: i for i, t in enumerate(record.order)}
    for j in range(min(k, len(rows))+1):
        for subset in combinations(rows, j):
            cover = with_defects(record, set(subset))
            if cover is not None:
                return {index[next(t for t in record.blocked if t not in cover)]: 1}
    weights = Counter()
    tickets = 1 << (len(rows)-1).bit_length()
    for i, pair in enumerate(rows.values()):
        for t in pair:
            weights[index[t]] += 1 + (i < tickets-len(rows))
    return dict(weights)
