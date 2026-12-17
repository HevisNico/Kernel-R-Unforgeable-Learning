"""Build the graph and its complete pre-insertion basis without a source coloring."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product

from moments import Row, ZERO, adjacency

INSERT = (0, 1)
SELECT = (2, 4)
QUERY = (5, 17)
CONTROL = (
    (0, 12), (0, 14), (0, 17), (0, 21), (1, 2), (1, 20), (2, 5), (2, 19),
    (3, 6), (3, 11), (3, 19), (4, 14), (4, 16), (5, 8), (5, 9), (6, 8),
    (6, 14), (7, 10), (7, 13), (7, 15), (7, 21), (8, 16), (8, 20), (8, 21),
    (9, 10), (9, 14), (9, 18), (10, 16), (11, 13), (11, 16), (11, 17),
    (12, 16), (12, 18), (13, 14), (13, 20), (15, 17), (15, 18), (18, 19),
    (18, 20), (19, 21),
)
# J from papers/three-coloring-span/check_span.py, vertices 0..3 are ports.
SWITCH = (
    (0, 8), (0, 11), (1, 4), (1, 6), (2, 5), (2, 8), (3, 4), (3, 10),
    (4, 7), (4, 9), (5, 6), (5, 9), (5, 11), (6, 7), (6, 10), (7, 12),
    (8, 12), (9, 12), (10, 12), (11, 12),
)


def different(word, pair):
    i, j = pair
    return word[i] != word[j]


def colorings(n, edges, pins=()):
    """Exhaustively enumerate a fixed block, optionally with pinned colors."""
    g = adjacency(n, edges)
    domains = [7] * n
    for v, color in pins:
        domains[v] = 1 << color

    def visit(free):
        if not free:
            yield tuple(mask.bit_length() - 1 for mask in domains)
            return
        i = min(free, key=lambda x: (domains[x].bit_count(), -len(g[x]), x))
        domain = domains[i]
        for bit in (1, 2, 4):
            if not bit & domain:
                continue
            domains[i] = bit
            changed = [j for j in g[i] if domains[j] & bit]
            for j in changed:
                domains[j] ^= bit
            if all(domains[j] for j in changed):
                yield from visit(free - {i})
            for j in changed:
                domains[j] |= bit
        domains[i] = domain

    yield from visit(set(range(n)))


def independent(words):
    """Keep original coloring witnesses, using elimination only for selection."""
    pivots = {}
    for word in words:
        row = Row(*(sum(1 << i for i, x in enumerate(word) if x == c) for c in (1, 2)))
        while row != ZERO:
            k = (row.pos | row.neg).bit_length()
            if row.neg.bit_length() == k:
                row = -row
            if k not in pivots:
                pivots[k] = row
                yield word
                break
            row -= pivots[k]


@lru_cache(maxsize=1)
def controls():
    return tuple(colorings(22, CONTROL))


@lru_cache(maxsize=1)
def switches():
    table = defaultdict(list)
    for word in colorings(13, SWITCH):
        table[word[:4]].append(word[4:])
    for x, y, a, b in product(range(3), repeat=4):
        assert bool(table[x, y, a, b]) == (x != y or a != b)
    changes = []
    for i in range(9):
        changes.append(next(
            (a, b, p, q)
            for a, b in product(range(3), repeat=2)
            for p, q in combinations(table[0, 1, a, b], 2)
            if p[:i] + p[i+1:] == q[:i] + q[i+1:]
        ))
    return table, changes


def graph(n, source):
    edges = list(CONTROL)
    for k, (u, v) in enumerate(source):
        start = 22 + n + 9 * k
        ports = (*SELECT, 22 + u, 22 + v, *range(start, start + 9))
        edges.extend(tuple(sorted((ports[i], ports[j]))) for i, j in SWITCH)
    return 22 + n + 9 * len(source), edges


def complete(control, data, source):
    table, _ = switches()
    x, y = (control[i] for i in SELECT)
    word = list(control) + list(data)
    for u, v in source:
        word.extend(table[x, y, data[u], data[v]][0])
    return tuple(word)


@lru_cache(maxsize=1)
def off_rows():
    off = [w for w in controls() if different(w, SELECT)]
    survivors = list(independent(w for w in off if different(w, INSERT)))
    lost = next(w for w in off if different(w, QUERY))
    anchor = next(w for w in off if different(w, INSERT) and (w[2], w[4]) == (0, 1))
    return survivors, lost, anchor


def old_basis(n, source):
    """Only the last row will violate INSERT. Never test the source."""
    survivors, lost, anchor = off_rows()

    def candidates():
        for control in survivors:
            yield complete(control, (0,) * n, source)
        for i in range(n):
            data = [0] * n
            data[i] = 1
            yield complete(anchor, data, source)
        for k, (u, v) in enumerate(source):
            start = 22 + n + 9 * k
            for a, b, p, q in switches()[1]:
                data = [0] * n
                data[u], data[v] = a, b
                row = complete(anchor, data, source)
                for block in (p, q):
                    yield row[:start] + block + row[start+9:]

    yield from independent(candidates())
    yield complete(lost, (0,) * n, source)


def replacement(source, coloring):
    """Translate a supplied proper source coloring into a replacement row."""
    active = next(w for w in controls() if different(w, INSERT)
                  and not different(w, SELECT) and different(w, QUERY))
    return complete(active, coloring, source)


def split_edges():
    """Adapt Exoo and Goedgebeur, Table 2. See README for the modifications."""
    steps = ((6, -23, -6), (9, 14, 23), (26, 33, -10),
             (18, -18, -14), (10, -26, -9), (18, 33, -18))
    removed = {(1, 15), (19, 33), (37, 51)}
    edges = []
    for i in range(66):
        for delta in (1, -1, *steps[i % 6]):
            j = (i + delta) % 66
            if i < j and (i, j) not in removed:
                if (i, j) in ((1, 2), (2, 28)):
                    edges.append((i + j - 2, 66))
                else:
                    edges.append((i, j))
    return edges


@lru_cache(maxsize=1)
def split_rows():
    edges = split_edges()
    # Terminals 2 and 66. A common color can always be renamed 0.
    assert next(colorings(67, edges, ((2, 0), (66, 0))), None) is None
    rows = list(colorings(67, edges, ((2, 0), (66, 1))))
    basis = list(independent(rows))
    assert len(basis) == 66
    return len(rows), [w[:2] + w[3:66] for w in basis]


def expand(order, edges):
    """Replace the old edges only. INSERT will remain a single edge."""
    out = []
    for k, (i, j) in enumerate(edges):
        first = order + 65 * k
        private = list(range(first, first + 65))
        ids = private[:2] + [i] + private[2:] + [j]
        out.extend(tuple(sorted((ids[u], ids[v]))) for u, v in split_edges())
    return order + 65 * len(edges), out


def lift(word, edges, *, changes=False):
    """Extend one word, optionally with 65 independent local changes per edge."""
    _, blocks = split_rows()
    if not changes:
        blocks = blocks[:1]
    for i, j in edges:
        a, b = word[i], word[j]
        assert a != b
        yield [tuple((a + (b - a) * x) % 3 for x in block) for block in blocks]


def expanded_basis(basis, edges):
    """Stream actual colorings. Keep the one invalidated row last."""
    basis = iter(basis)
    first = next(basis)
    blocks = list(lift(first, edges, changes=True))
    ref = first + tuple(x for choices in blocks for x in choices[0])
    yield ref
    for k, choices in enumerate(blocks):
        start = len(first) + 65 * k
        for change in choices[1:]:
            yield ref[:start] + change + ref[start+65:]
    for row in basis:
        yield row + tuple(x for choices in lift(row, edges) for x in choices[0])
