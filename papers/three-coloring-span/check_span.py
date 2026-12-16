"""Finite checks for The last dimension of the 3-coloring span.

Python 3.10+ standard library. Run with assertions enabled.
Off denotes an edge whose inequality is disabled by unequal selectors.
"""
from collections import defaultdict
from itertools import combinations, product
from random import Random

F = range(3)
INSIDE = range(4, 13)
EDGES = (
    (0, 8), (0, 11), (1, 4), (1, 6), (2, 5), (2, 8), (3, 4), (3, 10),
    (4, 7), (4, 9), (5, 6), (5, 9), (5, 11), (6, 7), (6, 10), (7, 12),
    (8, 12), (9, 12), (10, 12), (11, 12),
)
LEAF_PAIRS = ((0, 1), (1, 2), (2, 0))


def proper(edges, f):
    return all(f[u] != f[v] for u, v in edges)


def triangle_free(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and u not in adj[v]
        assert not adj[u] & adj[v]
        adj[u].add(v)
        adj[v].add(u)


def gate_table():
    """Enumerate all 3^13 assignments without relying on the proposed relation."""
    triangle_free(13, EDGES)
    assert all(v >= 4 for u, v in EDGES)
    table = defaultdict(list)
    for f in product(F, repeat=13):
        if proper(EDGES, f):
            table[f[:4]].append(f)
    for x, y, a, b in product(F, repeat=4):
        assert bool(table[x, y, a, b]) == (x != y or a != b)
    print("gate: 81 boundaries, %d colorings" % sum(map(len, table.values())))
    for y in (0, 1):
        print("  0%d counts:" % y, [len(table[0, y, a, b]) for a, b in product(F, repeat=2)])
    off = [r for (x, y, a, b), block in table.items() if (x, y) == (0, 1) for r in block]
    assert len(off) == 60
    # A single-coordinate difference gives a full linear direction over F_3.
    for i in INSIDE:
        assert any(p[i] != q[i] and p[:i]+p[i+1:] == q[:i]+q[i+1:]
                   for p, q in combinations(off, 2))
        assert any(f[i] == 2 for f in off)
    nonedges = [uv for uv in combinations(range(13), 2) if uv not in EDGES and uv != (0, 1)]
    freq = [sum(w[u] == w[v] for w in off) for u, v in nonedges]
    assert min(freq) > 0
    print("  isolated changes: 9, off nonedges: %d, minimum agreements: %d" %
          (len(freq), min(freq)))

    # Two distinct off gates can have one data vertex in common.
    # x,y are 0,1 in the first gate, and 0,1 or 1,0 in the second.
    options = {}
    for rev, axis, b, j in product((0, 1), (2, 3), F, INSIDE):
        options[rev, axis, b, j] = {
            ((1-r[j]) % 3 if rev else r[j]) for r in off
            if ((1-r[axis]) % 3 if rev else r[axis]) == b
        }
    tested = 0
    for rev, a, b in product((0, 1), (2, 3), (2, 3)):
        for i, j in product(INSIDE, repeat=2):
            assert any(options[0, a, v, i] & options[rev, b, v, j] for v in F)
            tested += 1
    print("  two-gate intersections:", tested)
    return table


def triangle_choices(a, b, z):
    return [(u, v) for u, v in product(F, repeat=2)
            if len({u, v, z}) == 3 and a != u and b != v]


def arithmetic_tests():
    for a, b, c in product(F, repeat=3):
        assert len(triangle_choices(a, b, c)) == (1 if a != b else 2*int(a == c))
        assert all(triangle_choices(*args) for args in ((a, b, c), (b, c, a), (c, a, b))) \
            == ((a+b+c) % 3 == 0)
    for s, x, y in product(F, repeat=3):
        pairs = [(r, t) for r, t in product(F, repeat=2)
                 if (s+x+r) % 3 == (r+y+t) % 3 == 0]
        assert pairs == [((-s-x) % 3, (s+x-y) % 3)]
    for a, b in product(F, repeat=2):
        count = sum(bool(triangle_choices(x, y, a) and triangle_choices(x, y, b))
                    for x, y in product(F, repeat=2))
        assert count == 6 + int(a == b)
    print("arithmetic: 27 triples, 27 updates, 9 endpoint pairs")


def checksum(t):
    return sum(t[::2])-sum(t[1::2])


class Base:
    """Build B. The first 2k vertices are the independent terminals."""

    def __init__(self, n, edges, k):
        assert k >= 2
        self.k = k
        self.n = n
        self.source = list(edges)
        self.t = 2*k
        self.order = self.t+2*k+1+n
        self.starts = list(range(self.t, self.t+k+1))
        self.aux = list(range(self.t+k+1, self.t+2*k+1))
        self.orig = list(range(self.t+2*k+1, self.order))
        self.edges, self.gates = [], []

        def implication(a, b, z):
            u, v = self.order, self.order+1
            self.order += 2
            self.edges += [(a, u), (b, v), (z, u), (z, v), (u, v)]
            self.gates.append((a, b, z))

        def triple(x, y, z):
            for args in ((x, y, z), (y, z, x), (z, x, y)):
                implication(*args)

        for i in range(k):
            triple(self.starts[i], 2*i, self.aux[i])
            triple(self.aux[i], 2*i+1, self.starts[i+1])
        for a, b in self.source:
            for z in (self.starts[0], self.starts[-1]):
                implication(self.orig[a], self.orig[b], z)
        assert self.order == 16*k+1+n+4*len(edges)
        assert len(self.edges) == 30*k+10*len(edges)
        assert all(x >= self.t or y >= self.t for x, y in self.edges)

    def coloring(self, t, source_coloring=None):
        """For checksum zero the caller supplies no source witness."""
        assert len(t) == self.t
        s, r = [0], []
        for x, y in zip(t[::2], t[1::2]):
            r.append((-s[-1]-x) % 3)
            s.append((-r[-1]-y) % 3)
        if s[-1] == 0:
            orig = [0]*self.n
        else:
            assert source_coloring is not None and proper(self.source, source_coloring)
            orig = list(source_coloring)
        f = list(t)+s+r+orig
        for a, b, z in self.gates:
            f.extend(triangle_choices(f[a], f[b], f[z])[0])
        assert len(f) == self.order and proper(self.edges, f)
        return f


class Wrapped:
    """The star and the three copies, with only the terminals identified."""

    def __init__(self, base, table):
        self.base = base
        self.table = table
        self.star = list(range(base.t, base.t+4))
        self.order = base.t+4
        self.edges = [(v, self.star[-1]) for v in self.star[:3]]
        self.boundaries = []
        for i, j in LEAF_PAIRS:
            vertices = list(range(base.t))+list(range(self.order, self.order+base.order-base.t))
            self.order += base.order-base.t
            for a, b in base.edges:
                self.boundaries.append((self.star[i], self.star[j], vertices[a], vertices[b]))
        self.skeleton = self.order
        for pins in self.boundaries:
            block = list(pins)+list(range(self.order, self.order+9))
            self.edges.extend((block[a], block[b]) for a, b in EDGES)
            self.order += 9
        assert self.order == 4+base.t+3*(base.order-base.t)+27*len(base.edges)
        assert len(self.edges) == 3+60*len(base.edges)
        triangle_free(self.order, self.edges)

    def sample(self, t, rng, witness=None):
        """Sample public colorings for finite tests. This distribution need not be uniform."""
        i = rng.randrange(3)
        x, y, center = rng.sample(range(3), 3)
        leaf = [y]*3
        for u in LEAF_PAIRS[i]:
            leaf[u] = x
        f = list(t)+leaf+[center]
        for branch in range(3):
            if branch == i:
                f.extend(self.base.coloring(t, witness)[self.base.t:])
            else:
                f.extend(rng.choices(range(3), k=self.base.order-self.base.t))
        assert len(f) == self.skeleton
        for u, v, a, b in self.boundaries:
            choices = self.table[f[u], f[v], f[a], f[b]]
            f.extend(rng.choice(choices)[4:])
        assert len(f) == self.order and proper(self.edges, f)
        return bytes(f)


class Rank:
    """Packed elimination over F_3. Each integer marks positions with one given value."""

    def __init__(self):
        self.rows = {}

    def add(self, f):
        a = int(''.join('1' if x == 1 else '0' for x in f), 2)
        b = int(''.join('1' if x == 2 else '0' for x in f), 2)
        while a | b:
            j = (a | b).bit_length()-1
            if b >> j:
                a, b = b, a
            if j not in self.rows:
                self.rows[j] = a, b
                return
            x, y = self.rows[j]
            zero1, zero2 = ~(a | b), ~(x | y)
            a, b = (a & zero2) | (zero1 & y) | (b & x), (b & zero2) | (zero1 & x) | (a & y)


def example(table, complete):
    # The two source graphs are K4 and K4 minus 23.
    edges = list(combinations(range(4), 2))
    if not complete:
        edges.pop()
    source = next((w for w in product(F, repeat=4) if proper(edges, w)), None)
    assert (source is None) == complete
    base = Base(4, edges, 2)
    h = Wrapped(base, table)
    for t in product(F, repeat=4):
        if not checksum(t) % 3 or source is not None:
            base.coloring(t, source)
    rng = Random(647)
    rows = []
    rank = Rank()
    # Check the easy witnesses on actual output graphs, including every internal vertex.
    for j in range(4096):
        x, y, z = rng.choices(range(3), k=3)
        f = h.sample([x, y, z, (x-y+z) % 3], rng)
        rows.append(f)
        if len(rank.rows) < h.order-1:
            rank.add(f)
    assert len(rank.rows) == h.order-1
    # Distinct columns separate every pair. Bit masks test all nonedge agreements.
    cols = list(zip(*rows))
    assert len(set(cols)) == h.order
    masks = [tuple(int(''.join('1' if x == i else '0' for x in v), 2) for i in F)
             for v in cols]
    es = {tuple(sorted(e)) for e in h.edges}
    for u, v in combinations(range(h.order), 2):
        a, b, c = masks[u]
        x, y, z = masks[v]
        assert bool((a & x) | (b & y) | (c & z)) == ((u, v) not in es)
    if source is not None:
        rank.add(h.sample([1, 0, 0, 0], rng, source))
    assert len(rank.rows) == h.order-int(complete)
    print("K4%s: vertices=%d edges=%d pairs=%d public_rank=%d witnessed_rank=%d" %
          ("" if complete else "-e", h.order, len(es), h.order*(h.order-1)//2,
           h.order-1, len(rank.rows)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks.")
    table = gate_table()
    arithmetic_tests()
    example(table, False)
    example(table, True)
