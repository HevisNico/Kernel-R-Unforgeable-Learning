"""Symbolic extension of every even quadratic functional, over F_3."""

from itertools import combinations, combinations_with_replacement, count
from typing import NamedTuple


class Row(NamedTuple):
    """Two disjoint bit sets for coefficients +1 and -1."""
    pos: int = 0
    neg: int = 0

    def __neg__(self):
        return Row(self.neg, self.pos)

    def __add__(self, other):
        a, b = self
        c, d = other
        return Row(((a ^ c) & ~(b | d)) | (b & d),
                   ((b ^ d) & ~(a | c)) | (a & c))

    def __sub__(self, other):
        return self + (-other)


ZERO = Row()


def adjacency(n, edges):
    g = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < j < n and j not in g[i]
        g[i].add(j)
        g[j].add(i)
    return g


def girth(g):
    """Find the shortest detour around each edge."""
    best = len(g) + 1
    for i, neighbors in enumerate(g):
        for j in neighbors:
            if j < i:
                continue
            seen = {i}
            frontier = neighbors - {j}
            length = 2
            while frontier and length < best:
                if j in frontier:
                    best = length
                    break
                seen |= frontier
                frontier = set().union(*(g[x] for x in frontier)) - seen
                length += 1
    return best if best <= len(g) else float("inf")


def extension(g):
    """Return the moments, each a linear form in c, D_i and all free M_ij."""
    vertices = range(len(g))
    seq = count()

    def free():
        return Row(1 << next(seq))

    c = free()
    d = [free() for i in vertices]
    m, a, b = {}, {}, {}
    moments = {(): c}
    for i in vertices:
        moments[i, i] = d[i]
    for i, j in combinations(vertices, 2):
        m[i, j] = m[j, i] = c - d[i] - d[j] if j in g[i] else free()
        a[i, j] = a[j, i] = -m[i, j] if j in g[i] else ZERO
        moments[i, j] = m[i, j]
        moments[i, i, j, j] = a[i, j]

    def put(i, j, k, row):
        b[i, j, k] = b[i, k, j] = row
        moments[tuple(sorted((i, i, j, k)))] = row

    independent = []
    for triple in combinations(vertices, 3):
        edges = [(i, j) for i, j in combinations(triple, 2) if i in g[j]]
        if not edges:
            independent.append(triple)
        elif len(edges) == 1:
            (i, j), = edges
            k, = set(triple) - {i, j}
            if g[j] & g[k]:
                i, j = j, i
            assert not g[j] & g[k]
            # In F_3 division by 2 is negation.
            value = -(m[j, k] + d[j] + d[k]) if g[i] & g[k] else ZERO
            put(i, j, k, value)
            put(j, i, k, -value)
            put(k, i, j, d[k])
        else:
            assert len(edges) == 2
            i, = set(edges[0]) & set(edges[1])
            j, k = set(triple) - {i}
            put(i, j, k, d[i] - c)
            put(j, i, k, c - d[i])
            put(k, i, j, c - d[i])

    for triple in independent:
        # Prescribed differences on at most three vertices.
        diffs = {j: {} for j in triple}
        for j, k in combinations(triple, 2):
            if g[j] & g[k]:
                i, = g[j] & g[k]
                l, = set(triple) - {j, k}
                diff = m[k, l] - m[j, l] - b[i, k, l] + b[i, j, l]
                diffs[j][k], diffs[k][j] = diff, -diff
        values = {}
        for start in triple:
            if start in values:
                continue
            values[start] = ZERO
            todo = [start]
            for j in todo:
                for k, diff in diffs[j].items():
                    if k not in values:
                        values[k] = values[j] - diff
                        todo.append(k)
                    assert values[j] - values[k] == diff
        for j in triple:
            k, l = set(triple) - {j}
            put(j, k, l, values[j])

    # Independent four-sets never occur in an edge product. Set them to zero
    # implicitly. Repeated visits to every other four-set must agree.
    for i, j in combinations(vertices, 2):
        if j in g[i]:
            for k, l in combinations([v for v in vertices if v not in (i, j)], 2):
                quad = tuple(sorted((i, j, k, l)))
                value = m[k, l] - b[i, k, l] - b[j, k, l]
                assert moments.setdefault(quad, value) == value
    return moments, next(seq)


def verify(g):
    """Check all columns at once by multiplying the original equations."""
    moments, dimension = extension(g)
    vertices = range(len(g))
    edges = [(i, j) for i, j in combinations(vertices, 2) if j in g[i]]
    assert dimension == 1 + len(g) * (len(g) + 1) // 2 - len(edges)
    free = [()] + [(i, j) for i, j in combinations_with_replacement(vertices, 2)
                   if i not in g[j]]
    assert {moments[t] for t in free} == {Row(1 << i) for i in range(dimension)}

    def evaluate(term):
        if len(term) % 2:
            return ZERO
        # The only reducible terms here contain x_i^3 or x_i^4.
        t = sorted(term)
        if len(t) == 4:
            if t[0] == t[2]:
                t = t[2:]
            elif t[1] == t[3]:
                t = t[:2]
        return moments[tuple(t)]

    for degree in range(3):
        for t in combinations_with_replacement(vertices, degree):
            for i, j in edges:
                lhs = evaluate(t + (i, i)) + evaluate(t + (i, j)) + evaluate(t + (j, j))
                assert lhs == evaluate(t), (i, j, t)
    return dimension
