"""Generate the three-selector examples and their parity variants. For tests only."""

from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parent / 'safe-deletion')]
from check import build
from safe_deletion import Recording, split_blocked, split_writers


def core(k):
    """Return the clauses before splitting the two long disjunctions and a model."""
    if k < 2:
        raise ValueError('Need at least two groups')
    x, s = 1, 2
    n = 2
    clauses, zs, ones = [], [], {x, s}

    def fresh(h):
        nonlocal n
        n += h
        return tuple(range(n - h + 1, n + 1))

    def pad(lit, h):
        p, q = fresh(h), fresh(h)
        clauses.extend((lit, a, b) for a, b in product(p, q))
        for side in (p, q):
            ones.update(side)
            for i in range(h):
                clauses.append((-side[i], -side[(i+1) % h], side[(i+3) % h]))

    pad(-x, 7)
    pad(-s, 10)
    for _ in range(k):
        a, b, c = fresh(3), fresh(3), fresh(3)
        z, = fresh(1)
        zs.append(z)
        for group in (a, b, c):
            clauses.append(tuple(-v for v in group))
            for v in group:
                pad(v, 8)
        u = dict(zip(product(a, b), fresh(9)))
        v = dict(zip(product(a, c), fresh(9)))
        for d in (u, v):
            ones.update(d.values())
            clauses.extend((i, j, d[i, j]) for i, j in d)
        clauses.extend((-z, -u[i, j], -v[i, t]) for i, j, t in product(a, b, c))
    clauses.extend([(x, *zs), (s, *zs)])
    return clauses, ones


def ternary(k, edges=()):
    """Optionally place the mark across a parity network on a simple cubic graph."""
    clauses, ones = core(k)
    n = max(abs(v) for c in clauses for v in c)
    out = []
    for c in clauses:
        while len(c) > 3:
            n += 1
            out.append((c[0], c[1], n))
            c = (-n, *c[2:])
        out.append(c)
    if not edges:
        return n, out, 1, ones

    graph = [tuple(sorted(e)) for e in edges]
    vertices = sorted({i for e in graph for i in e})
    assert len(set(graph)) == len(graph) and all(i != j for i, j in graph)
    assert all(sum(i in e for e in graph) == 3 for i in vertices)
    # Subdivide one edge twice. The two new vertices also see x and the new mark.
    i, j = graph.pop()
    a, b = max(vertices) + 1, max(vertices) + 2
    graph.extend([(i, a), (b, j), (a, b)])
    mark = n + 1
    incident = {v: [] for v in vertices}
    incident.update({a: [1], b: [mark]})
    for n, (i, j) in enumerate(graph, mark + 1):
        incident[i].append(n)
        incident[j].append(n)
    ones.update((mark, n))  # Only the middle edge is one.
    for row in incident.values():
        for bits in product((0, 1), repeat=3):
            if sum(bits) % 2:
                out.append(tuple(-v if b else v for b, v in zip(bits, row)))
    return n, out, mark, ones


def recording(n, clauses, mark):
    """Use a fixed reference independent of a solution. Erase every lesson name."""
    catalogue, _ = build(n, clauses, mark)
    active = ['A0', 'R0'] + [j for j in catalogue if j.startswith(('M', 'H', 'Z', 'T', 'P1.'))]
    blocked = ['N0', 'N1'] + sorted(catalogue.keys() - set(active) - {'N0', 'N1', 'D'})
    ports = {p: i for i, p in enumerate(sorted(set().union(*catalogue.values())))}
    lessons = {j: frozenset(ports[p] for p in t) for j, t in catalogue.items()}
    record = Recording(lessons[j] for j in active + blocked + ['D'])
    assert len(record.writers) == len(active) + 1
    assert record.conflict() == (lessons['N0'], lessons['N1'])
    return record, lessons


def public(record):
    ids = {s: i for i, s in enumerate(record.order)}
    return dict(enumerate(record.order)), ids[record.last], tuple(map(ids.get, record.conflict()))


def repaired(clauses, ones, lessons):
    """Build a cover independently of inference. The marked variable is true."""
    use = {'A1', 'N1', 'Tread'} | {f'L{i}' for i in range(len(clauses) + 2)}
    for j, c in enumerate(clauses):
        first = next(t for t, lit in enumerate(c) if (abs(lit) in ones) == (lit > 0))
        use.add(('B' if first else 'H') + str(j))
        for t, lit in enumerate(c):
            slot = f'{j}.{t}'
            value = int(abs(lit) in ones)
            use.add(('T' if value else 'F') + slot)
            if t == first:
                use.add('Q' + slot)
            else:
                use.update(('Z' + slot, f'P{value}.' + slot))
    return {lessons[j] for j in use}


def split(record, solution):
    """Apply both safe-deletion transformations and lift the independent cover."""
    left, copies = split_blocked(record)
    right, controls = split_writers(left)
    assert tuple(copies[controls[c]] for c in right.conflict()) == record.conflict()
    kept = solution.intersection(record.writers)
    kept.update(t for t, j in copies.items() if j in solution)
    private = left.writers[len(record.writers)-1:-1]
    kept.update(w for w, j in zip(private, record.blocked, strict=True) if j not in solution)
    pair_at = {next(iter(t & left.ports)): t for t in right.writers[:-1]}
    result = kept.intersection(left.blocked)
    for w in left.writers[:-1]:
        pairs = [pair_at[p] for p in w]
        if w in kept:
            result.update(pairs)
        else:
            result.add(frozenset().union(*pairs) - w)
    return right, result, copies
