"""Finite checks for 'When do two fixed vertices have to agree?'

Run python3 -B adjacency.py with assertions enabled, Python 3.10 or later.
All graphs are simple. Only the palette triangle is fixed in the search.
"""

from collections import Counter
from itertools import combinations, product
from math import comb


def edge(u, v):
    assert u != v
    return (min(u, v), max(u, v))


def put(edges, u, v):
    e = edge(u, v)
    assert e not in edges
    edges.add(e)


class Graph:
    def __init__(self):
        self.size = 3
        self.fixed = set(combinations(range(3), 2))
        self.cells = []
        self.primary = []

    def node(self, *neighbors):
        v = self.size
        self.size += 1
        for u in neighbors:
            put(self.fixed, u, v)
        return v

    def bit(self):
        v = self.node(2)
        self.primary.append(v)
        return v

    def neg(self, x):
        return self.node(2, x)

    def image(self, x, a, b):
        """Fresh vertex with colors a,b on Boolean inputs 0,1."""
        assert a != b and {a, b} <= {0, 1, 2}
        if 2 not in (a, b):
            return self.neg(x) if a == 1 else self.neg(self.neg(x))
        shared = min(a, b)
        other = 1 - shared
        # The triangle sends shared to 2 and other to shared.
        z = x if (a, b)[shared] == 2 else self.neg(x)
        y = self.node(other, z)
        self.node(shared, z, y)
        return y

    def implies(self, x, y):
        put(self.fixed, self.image(x, 0, 2), self.image(y, 2, 1))

    def both(self, x, y):
        t = self.node(2)
        self.implies(t, x)
        self.implies(t, y)
        self.node(self.neg(x), self.image(y, 2, 1), self.image(t, 2, 0))
        return t

    def either(self, x, y):
        return self.neg(self.both(self.neg(x), self.neg(y)))

    def less(self, a, b):
        # Prepend a bit to two suffixes, starting at their last bit.
        lt = None
        for x, y in reversed(list(zip(a, b, strict=True))):
            nx = self.neg(x)
            first = self.both(nx, y)
            if lt is None:
                lt = first
            else:
                lt = self.either(first, self.both(self.either(nx, y), lt))
        return lt

    def decode(self, q, address):
        flags = [q]
        for x in address:
            literals = [self.neg(x), x]
            flags = [self.both(f, z) for f in flags for z in literals]
        return flags

    def read(self, port, q, index, row_bits, guess):
        rows = self.decode(q, index[:row_bits])
        cols = self.decode(q, index[row_bits:])
        left = [(self.image(u, 0, 2), self.node(1, 2)) for u in rows]
        right = [(self.image(self.both(f, z), 1, 2),
                  self.image(self.both(f, self.neg(z)), 1, 2))
                 for f in cols for z in guess]
        for r, pair in enumerate(left):
            for col, ends in enumerate(right):
                pos = r * len(right) + col
                self.cells.append(((port, r, col), pos, pair, ends))

    def switches(self, data):
        edges = set(self.fixed)
        for _, pos, (l, dummy), h in self.cells:
            put(edges, l, h[data[pos]])
            put(edges, dummy, h[1 - data[pos]])
        return edges


def build(w, row_bits, width, extra=0):
    g = Graph()
    q = g.bit()
    p = g.node(1, 2)
    a, b, guess = [[g.bit() for _ in range(k)] for k in (w, w, width)]
    for x in a + b + guess:
        g.implies(x, q)
    g.implies(q, g.less(a, b))
    g.read(0, q, a, row_bits, guess)
    g.read(1, q, b, row_bits, guess)
    if extra:
        lock = g.image(q, 0, 2)
        for _ in range(extra):
            g.node(2, lock)
    assert edge(p, q) not in g.fixed
    return g, p, q


def neighbors(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def colorings(g, edges):
    """Enumerate by edge propagation and branching. No gate semantics."""
    adj = neighbors(g.size, sorted(edges))
    order = g.primary + list(range(g.size))

    def visit(dom, stack):
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if not dom[u] & dom[v]:
                    continue
                dom[v] ^= dom[u]  # remove the one color now fixed at u
                if not dom[v]:
                    return
                if dom[v].bit_count() == 1:
                    stack.append(v)
        for u in order:
            if dom[u].bit_count() > 1:
                for c in (1, 2, 4):
                    if c & dom[u]:
                        child = dom.copy()
                        child[u] = c
                        yield from visit(child, [u])
                return
        yield tuple(x.bit_length() - 1 for x in dom)

    yield from visit([1, 2, 4] + [7] * (g.size - 3), [0, 1, 2])


def rank(colors):
    """The all-ones vector restores the global color translations."""
    basis = {}
    for c in [(1,) * len(colors[0])] + colors:
        row = list(c)
        while any(row):
            i = next(i for i, t in enumerate(row) if t)
            if i not in basis:
                basis[i] = [(x * row[i]) % 3 for x in row]
                break
            row = [(x - row[i] * y) % 3 for x, y in zip(row, basis[i])]
    return len(basis)


def test_gates():
    for a, b in product(range(3), repeat=2):
        if a == b:
            continue
        g = Graph()
        x = g.bit()
        y = g.image(x, a, b)
        assert sorted((c[x], c[y]) for c in colorings(g, g.fixed)) == [(0, a), (1, b)]
    g = Graph()
    x, y = g.bit(), g.bit()
    t = g.both(x, y)
    assert sorted((c[x], c[y], c[t]) for c in colorings(g, g.fixed)) == [
        (a, b, a & b) for a, b in product(range(2), repeat=2)]
    print("Six Boolean recodings and four AND rows extend uniquely.")


def test_graphs(w, row_bits, width, extra=0):
    g, p, q = build(w, row_bits, width, extra)
    n = 2 ** w
    hist = Counter()
    baseline = degrees = None
    for data in product(range(2), repeat=n * width):
        words = [data[i:i + width] for i in range(0, len(data), width)]
        expected = [(i, j, words[i]) for i, j in combinations(range(n), 2)
                    if words[i] == words[j]]
        graph = g.switches(data)
        deg = [len(row) for row in neighbors(g.size, graph)]
        colors = list(colorings(g, graph))
        off = [c for c in colors if c[p] == c[q]]
        if baseline is None:
            baseline, degrees = off, deg
        assert baseline == off and len(off) == 1 and degrees == deg
        assert not any(off[0][i] for i in g.primary)
        active = [c for c in colors if c[q] != c[p]]
        assert sorted(colorings(g, graph | {edge(q, p)})) == sorted(active)
        certs = []
        for c in active:
            bits = [c[k] for k in g.primary[1:]]
            i, j = (sum(x << a for a, x in enumerate(reversed(part)))
                    for part in (bits[:w], bits[w:2 * w]))
            certs.append((i, j, tuple(bits[2 * w:])))
        assert sorted(certs) == sorted(expected * (2 ** extra))
        dim = rank(colors)
        if not expected:
            assert dim == 2
        else:
            assert dim >= 3 + extra
        if extra:
            profiles = Counter(c[-extra:] for c in active)
            assert all(profiles[z] == len(expected) for z in product(range(2), repeat=extra))
            assert off[0][-extra:] == (1,) * extra
        hist[len(active)] += 1
    print(f"{n} words of width {width}, {extra} free coordinates, {g.size} vertices,"
          f" {len(graph)} edges, {sum(hist.values())} graphs")
    print("  normalized separating colorings -> graphs", dict(sorted(hist.items())))


def test_matrix_family():
    """Filter the fixed graph's colorings by the edges of all 2^16 matrices."""
    g, p, q = build(2, 2, 4)
    nbits = 16
    valid = [set() for _ in range(1 << nbits)]
    off = templates = 0
    for coloring in colorings(g, g.fixed):
        templates += 1
        allowed = [{0, 1} for _ in range(nbits)]
        for _, pos, (u, v), h in g.cells:
            for d in (0, 1):
                if coloring[u] == coloring[h[d]] or coloring[v] == coloring[h[1 - d]]:
                    allowed[pos].discard(d)
        if coloring[p] == coloring[q]:
            assert all(len(s) == 2 for s in allowed)
            off += 1
            continue
        _, a, b, c, d, *z = [coloring[v] for v in g.primary]
        witness = (2 * a + b, 2 * c + d, sum(x << k for k, x in enumerate(z)))
        for data in product(*allowed):
            key = sum(x << k for k, x in enumerate(data))
            assert witness not in valid[key]
            valid[key].add(witness)
    assert off == 1 and templates == 97
    hist = Counter()
    for key, found in enumerate(valid):
        words = [(key >> (4 * i)) & 15 for i in range(4)]
        assert found == {(i, j, words[i]) for i, j in combinations(range(4), 2)
                         if words[i] == words[j]}
        hist[len(found)] += 1
    print(f"Four width-four words: {templates} fixed-graph colorings,"
          f" {len(valid)} matrices filtered by their actual edges.")
    print("  normalized separating colorings -> graphs", dict(sorted(hist.items())))


def test_split(w, row_bits, width):
    """Replace each vertex by a chain of equality gadgets on a grid."""
    g, p, q = build(w, row_bits, width)
    fixed = set()
    centers = {}
    owners = []
    locations = []

    def node(owner, xy):
        u = len(owners)
        owners.append(owner)
        locations.append(xy)
        return u

    def port(v, xy=None):
        # The edge between the two centers forces all terminals to agree.
        a, b = node((v, 1), xy), node((v, 2), xy)
        put(fixed, a, b)
        terminal = node((v, 0), xy)
        for u in (a, b):
            put(fixed, u, terminal)
        if v in centers:
            link = node((v, 0), xy)
            for u in (*centers[v], a, b):
                put(fixed, link, u)
        centers[v] = (a, b)
        return terminal

    for u, v in sorted(g.fixed):
        put(fixed, port(u), port(v))
    pair = edge(port(p), port(q))
    cells = []
    for xy, pos, left, right in g.cells:
        cells.append((pos, [port(v, xy) for v in left],
                      [port(v, xy) for v in right]))
    assert len(centers) == g.size
    host = fixed | {pair}
    for _, left, right in cells:
        for u, v in product(left, right):
            put(host, u, v)
    degree = max(map(len, neighbors(len(owners), host)))
    assert degree == 4
    for u, v in host:
        x, y = locations[u], locations[v]
        if x and y:
            assert x[0] == y[0] and abs(x[1] - y[1]) + abs(x[2] - y[2]) <= 1
    assert max(Counter(z for z in locations if z).values()) <= 16
    m = (2 ** w) * width
    data_sets = [(0,) * m, (1,) * m, (0, 1) * (m // 2)]
    if w == 1:
        data_sets = list(product(range(2), repeat=m))
    previous = None
    tested = 0
    for data in data_sets:
        active = fixed.copy()
        for pos, left, right in cells:
            for j in (0, 1):
                put(active, left[j], right[j ^ data[pos]])
        deg = list(map(len, neighbors(len(owners), active)))
        assert previous is None or deg == previous
        previous = deg
        assert active <= host and pair not in active
        graph = g.switches(data)
        for c in colorings(g, graph):
            lifted = [(c[v] + t) % 3 for v, t in owners]
            assert all(lifted[u] != lifted[v] for u, v in active)
            assert (lifted[pair[0]] == lifted[pair[1]]) == (c[p] == c[q])
            tested += 1
            if w > 1:
                break
    print(f"Host for {m} data bits: {len(owners)} vertices, {len(host)} slots,"
          f" maximum degree {degree}, {tested} lifts.")


def test_outer():
    totals = [0, 0]
    for t in range(1, 11):
        for f in product(range(2), repeat=t + 1):
            if min(f) == max(f):
                continue
            totals[0] += 1
            degrees = []
            for p in (2, 3):
                coeffs = [sum((-1) ** (k - j) * comb(k, j) * f[j]
                              for j in range(k + 1)) % p for k in range(t + 1)]
                d = max(k for k in range(t + 1) if coeffs[k])
                degrees.append(d)
                # With r true inputs, j of those and k of the false ones
                # are passed by the selectors. Group equal summands.
                for r in range(d + 1):
                    val = sum((-1) ** (d - j - k) * comb(r, j) * comb(d - r, k) * f[j]
                              for j in range(r + 1) for k in range(d - r + 1))
                    assert val % p == coeffs[d] * (r == d)
                    totals[1] += 1
            assert 2 * degrees[0] + 3 * degrees[1] > t + 1
    print(f"{totals[0]} nonconstant symmetric tables, {totals[1]} selector sums.")


if __name__ == "__main__":
    assert __debug__
    test_gates()
    test_graphs(1, 1, 2)
    test_graphs(2, 1, 2)
    test_graphs(1, 0, 2, 4)
    test_graphs(2, 1, 1, 3)
    test_matrix_family()
    test_split(1, 1, 2)
    test_split(5, 4, 10)
    test_outer()
