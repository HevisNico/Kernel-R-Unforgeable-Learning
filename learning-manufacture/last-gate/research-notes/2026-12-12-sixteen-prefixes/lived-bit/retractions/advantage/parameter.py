"""Pattern embeddings and short certificates for repairs with few defects."""
from collections import defaultdict
from bisect import bisect_right

from odd import wire
from defects import conflict_rows


def embed(sizes, relations, seed=87):
    """One variable per colour with domain range(sizes[i]).

    relations[i, j] is the set of allowed pairs for the pattern edge
    i < j. Each colour has at least one incident pattern edge.
    """
    if not sizes or any(s < 1 for s in sizes):
        raise ValueError('Expected nonempty colour classes')
    if any(not 0 <= i < j < len(sizes) for i, j in relations):
        raise ValueError('Expected increasing pattern edges')
    if set(range(len(sizes))) != {v for e in relations for v in e}:
        raise ValueError('Drop isolated colours first')
    equations = []
    labels = []

    def new():
        labels.append(len(labels))
        return len(labels)-1

    def equal(x, y):
        equations.append(((x,), (y,)))

    unit = new()
    boundaries = {}
    for (i, j), pairs in sorted(relations.items()):
        entries = sorted(set(pairs))
        if any(not (0 <= x < sizes[i] and 0 <= y < sizes[j]) for x, y in entries):
            raise ValueError('Pair outside a colour class')
        sides = defaultdict(list)
        for col, vertex in enumerate((i, j)):
            path = [(new(), new()) for _ in range(len(entries)+1)]
            for a, b in path:
                equations.append(((a, b), (unit,)))
            equal(path[0][0], unit)
            equal(path[-1][1], unit)
            order = sorted(entries, key=lambda e: e[col])
            for s, e in enumerate(order):
                sides[e].append((path[s+1][0], path[s][1]))
            offset = 0
            for value in range(sizes[vertex]-1):
                while offset < len(order) and order[offset][col] <= value:
                    offset += 1
                bit = path[offset][0]
                key = (vertex, value)
                if key in boundaries:
                    equal(boundaries[key], bit)
                else:
                    boundaries[key] = bit
        for e in entries:
            equations.append(tuple(sides[e]))
    return wire(0, labels, equations, {}, unit, [], seed).base


class Index:
    """Precompute the signed forest and two tables of rectangle counts."""

    def __init__(self, rec):
        # Vertex 0 is the fixed zero. The rest are indexed lessons.
        n = len(rec.order)+1
        self.n = n
        self.rec = rec
        self.rows = {}
        ids = {lesson: i+1 for i, lesson in enumerate(rec.order)}
        candidates = defaultdict(list)
        for t in rec.blocked:
            for v in t:
                candidates[v].append(ids[t])
        edges = [(0, ids[rec.last], 1)]
        for owner in rec.writers:
            x = ids[owner]
            for v in owner:
                row = candidates[v]
                if len(row) == 2:
                    y, z = row
                    self.rows[v] = (x, y, z)
                    edges.extend([(0, x, 1), (y, z, 1)])
                else:
                    edges.append((x, row[0] if row else 0, 0))

        adjacency = [[] for _ in range(n)]
        for a, b, t in edges:
            adjacency[a].append((b, t))
            adjacency[b].append((a, t))
        self.base = [-1]*n
        self.pos = [-1]*n
        self.order = []
        self.root = [-1]*n
        for r in range(n):
            if self.base[r] != -1:
                continue
            stack = [(r, 0)]
            while stack:
                a, colour = stack.pop()
                if self.base[a] != -1:
                    continue
                self.base[a] = colour
                self.root[a] = r
                self.pos[a] = len(self.order)
                self.order.append(a)
                stack.extend((b, colour ^ t) for b, t in adjacency[a] if self.base[b] == -1)
        self.count = [[[0]*(n+1) for _ in range(n+1)] for _ in range(2)]
        for a, b, t in edges:
            self.count[self.base[a] ^ self.base[b] ^ t][self.pos[a]+1][self.pos[b]+1] += 1
        for table in self.count:
            for i in range(1, n+1):
                for j in range(1, n+1):
                    table[i][j] += table[i-1][j]+table[i][j-1]-table[i-1][j-1]

    def certificate(self, cover):
        """Encode a repair, normalizing unaffected components to the tree colours."""
        writers = set(self.rec.writers)
        bits = [0]+[int((t in writers) != (t in cover)) for t in self.rec.order]
        defects = [v for v, pair in conflict_rows(self.rec).items() if not cover.intersection(pair)]
        touched = {self.root[u] for v in defects for u in self.rows[v]}
        delta = [bits[u] ^ self.base[u] if self.root[u] in touched else 0
                 for u in self.order]
        cuts = [i for i in range(1, self.n) if delta[i] != delta[i-1]]
        return defects, cuts

    def valid(self, defects, cuts):
        """Check a certificate using O((d+1)^2) word operations with indexed rows."""
        d = len(defects)
        if len(set(defects)) != d or len(cuts) > 8*d:
            return False
        limits = [0, *cuts, self.n]
        parts = list(zip(limits, limits[1:]))
        if any(a >= b for a, b in parts):
            return False
        for v in defects:
            if v not in self.rows:
                return False
            for a in self.rows[v]:
                if self.base[a] ^ (bisect_right(cuts, self.pos[a]) % 2):
                    return False
        bad = 0
        for i, (a, b) in enumerate(parts):
            for j, (c, e) in enumerate(parts):
                table = self.count[1 ^ ((i ^ j) & 1)]
                bad += table[b][e]-table[a][e]-table[b][c]+table[a][c]
        return bad == 2*d

    def recover(self, cuts):
        writers = set(self.rec.writers)
        use = set()
        for u, t in enumerate(self.rec.order, 1):
            value = self.base[u] ^ (bisect_right(cuts, self.pos[u]) % 2)
            if bool(value) != (t in writers):
                use.add(t)
        return frozenset(use)
