"""Finite checks for Local observations and the 3-coloring span.

Python 3.10+ standard library. Run with assertions enabled.
All indices in the checker start at zero, including copy labels.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

F = range(3)
SWITCH = (
    (0, 8), (0, 11), (1, 4), (1, 6), (2, 5), (2, 8), (3, 4), (3, 10),
    (4, 7), (4, 9), (5, 6), (5, 9), (5, 11), (6, 7), (6, 10), (7, 12),
    (8, 12), (9, 12), (10, 12), (11, 12),
)


def proper(edges, colors):
    return all(colors[u] != colors[v] for u, v in edges)


def enumerate_graph(n, edges):
    """Enumerate colorings from the edges alone, with an adaptive vertex order."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and u not in adj[v]
        adj[u].add(v)
        adj[v].add(u)
    colors = [-1] * n

    def visit(left):
        if not left:
            yield tuple(colors)
            return
        v = max(left, key=lambda x: (len(adj[x] - left), len(adj[x]), -x))
        for c in sorted(set(F) - {colors[u] for u in adj[v]}):
            colors[v] = c
            yield from visit(left - {v})
        colors[v] = -1

    yield from visit(set(range(n)))


class Graph:
    def __init__(self, vertices):
        self.n = vertices
        self.edges = []
        self.triangles = []

    def imply(self, a, b, c):
        p, q = self.n, self.n + 1
        self.n += 2
        self.edges.extend([(a, p), (b, q), (p, q), (p, c), (q, c)])
        self.triangles.append((a, b, c))

    def zero(self, a, b, c):
        self.imply(a, b, c)
        self.imply(b, c, a)
        self.imply(c, a, b)

    def complete(self, prefix):
        colors = list(prefix)
        for a, b, c in self.triangles:
            p, q = next((p, q) for p, q in product(F, repeat=2)
                        if len({p, q, colors[c]}) == 3
                        and colors[a] != p and colors[b] != q)
            colors.extend([p, q])
        assert len(colors) == self.n and proper(self.edges, colors)
        return tuple(colors)


def gadgets():
    switch = {}
    for w in enumerate_graph(13, SWITCH):
        switch.setdefault(w[:4], w)
    for x, y, a, b in product(F, repeat=4):
        assert ((x, y, a, b) in switch) == (x != y or a != b)

    # u, v, left, right, d, w followed by the fourteen private triangle vertices.
    link = Graph(6)
    link.imply(2, 3, 4)
    link.zero(0, 4, 5)
    link.zero(1, 2, 5)
    assert (link.n, len(link.edges)) == (20, 35)
    completions = list(enumerate_graph(link.n, link.edges))
    table = {w[:4]: w for w in completions}
    for u, v, left, right in product(F, repeat=4):
        assert ((u, v, left, right) in table) == (left != right or u == v)
    print(f"switch: {len(switch)} extendible boundaries")
    print(f"link: {len(table)} extendible boundaries, {len(completions)} colorings")
    return switch, link, table


def row_graph(q):
    # Palette 0,1,2. The internal bits start at 3.
    row = Graph(q + 2)
    row.edges = [(v, 2) for v in range(3, q + 2)]
    for i in range(4, q + 2):
        row.imply(i - 1, 1, i)
    assert (row.n - 3, len(row.edges)) == (3*q - 5, 6*q - 11)
    return row


def check_rows():
    count = 0
    for q in range(3, 9):
        row = row_graph(q)
        words = set()
        for f in enumerate_graph(row.n, row.edges + [(0, 1), (0, 2), (1, 2)]):
            words.add((f[:3], f[3:q+2]))
            count += 1
        assert words == {(p, (p[0],)*i + (p[1],)*(q-1-i))
                         for p in product(F, repeat=3) if len(set(p)) == 3
                         for i in range(q)}
    print(f"rows: q=3..8, {count} colorings including all palettes")


def schedule(allowed, requests):
    """Return labels meeting inclusive interval requests, or None."""
    reachable = {0: ()}
    for j, labels in enumerate(allowed):
        following = {}
        for label in labels:
            mask = sum(1 << k for k, (lo, hi, i) in enumerate(requests)
                       if lo <= j <= hi and i == label)
            for seen, path in reachable.items():
                following.setdefault(seen | mask, path + (label,))
        reachable = following
    return reachable.get((1 << len(requests)) - 1)


def meets(path, requests):
    return all(i in path[lo:hi+1] for lo, hi, i in requests)


def check_schedules():
    # Exhaust every nonempty allowed-label set on two rows, every family
    # of requests on those rows, then stress longer intervals separately.
    choices = [tuple(i for i in range(3) if mask >> i & 1) for mask in range(1, 8)]
    universe = [(lo, hi, i) for lo, hi in [(0, 0), (0, 1), (1, 1)] for i in F]
    cases = possible = 0
    for allowed in product(choices, repeat=2):
        for bits in range(1 << len(universe)):
            req = [c for j, c in enumerate(universe) if bits >> j & 1]
            path = schedule(allowed, req)
            found = any(meets(p, req) for p in product(*allowed))
            assert found == (path is not None)
            if found:
                assert meets(path, req) and all(v in a for v, a in zip(path, allowed))
            possible += found
            cases += 1
    assert schedule([(), (0,)], []) is None
    print(f"interval DP: {cases} cases vs exhaustive search, {possible} feasible")


def move_records(table):
    """Force changes inside chains, move the labels, and replay every pin."""
    rng = Random(111)
    cases = changed = 0
    for p in range(1, 9):
        r, q = 4*p, 4*p+1
        for _ in range(100):
            # One chain per touched copy. Draw row labels, then a legal
            # path which may change at each occurrence of its own label.
            labels = tuple(rng.randrange(p + 1) for _ in range(r))
            pins = [(rng.choice(('row', 'node', 'private', 'data')),
                     rng.randrange(p), rng.randrange(r)) for _ in range(p)]
            frozen = {j for kind, _, j in pins if kind == 'row'}
            touched = sorted({i for kind, i, _ in pins if kind != 'row'})
            requests = [(0, r-1, i) for i in touched]
            chains = []
            for i in touched:
                nodes = [rng.randrange(3)]
                for label in labels:
                    nodes.append(rng.randrange(3) if label == i else nodes[-1])
                marked = {j for kind, k, j in pins if kind == 'private' and k == i}
                frozen.update(marked)
                cuts = {0, r} | {j+1 for kind, k, j in pins if kind == 'node' and k == i}
                cuts |= marked | {j+1 for j in marked}
                cuts = sorted(cuts)
                for a, b in zip(cuts, cuts[1:]):
                    if nodes[a] != nodes[b] and a not in marked:
                        requests.append((a, b-1, i))
                chains.append((i, nodes, marked, cuts))
            assert len(frozen) <= p and len(requests) <= 3*p
            # Labels outside the requests are interchangeable if the row is free.
            options = [(labels[j],) if j in frozen else tuple(touched) + (q-1,)
                       for j in range(r)]
            path = schedule(options, requests)
            assert path is not None and meets(path, requests)
            assert all(labels[j] == path[j] for j in frozen)
            changed += path != labels
            for i, old, marked, cuts in chains:
                new = [old[0]]
                for a, b in zip(cuts, cuts[1:]):
                    for j in range(a, b):
                        new.append(old[b] if path[j] == i else new[-1])
                assert all(new[j] == old[j] for j in cuts)
                for j, label in enumerate(path):
                    word = table[new[j], new[j+1], int(i > label), int(i >= label)]
                    if j in marked:
                        x = labels[j]
                        assert word == table[old[j], old[j+1], int(i > x), int(i >= x)]
            cases += 1
    print(f"record moves: {cases} cases, {changed} label sequences changed")


def base(complete):
    # k=2, x1,y1,x2,y2 first, s0,s1,s2 next, two accumulator helpers,
    # then the four vertices of the source.
    g = Graph(13)
    for i in range(2):
        g.zero(4+i, 2*i, 7+i)
        g.zero(7+i, 2*i+1, 5+i)
    source = list(combinations(range(4), 2))
    if not complete:
        source.pop()
    for u, v in source:
        for c in (4, 6):
            g.imply(9+u, 9+v, c)
    assert all(max(a, b) >= 4 for a, b in g.edges)
    source_word = next((f for f in product(F, repeat=4) if proper(source, f)), None)
    lifts = {}
    for x, y, z, w in product(F, repeat=4):
        value = (x-y+z-w) % 3
        if value and source_word is None:
            continue
        lifts[x, y, z, w] = g.complete(
            [x, y, z, w, 0, (x-y) % 3, value, -x % 3, (-x+y-z) % 3]
            + list(source_word if value else (0,)*4))
    return g, lifts


def check_fibers(lifts, complete):
    # Test the terminal completion argument on every projection of size <=3.
    tests = 0
    for s in range(4):
        for support in combinations(range(4), s):
            for word in product(F, repeat=s):
                sums = {f[6] for w, f in lifts.items()
                        if tuple(w[i] for i in support) == word}
                assert sums == ({0} if complete else set(F))
                tests += 1
    return tests


def example(complete, switch, link, table):
    """Build full witnesses as repeated blocks. Count every block occurrence.

    The three outer copies are identical with all switches on. Link and
    switch blocks of the same type share a template, never a private vertex.
    """
    g, lifts = base(complete)
    tests = check_fibers(lifts, complete)
    t = 3
    r, q = 8*t, 8*t+1
    row = row_graph(q)
    label = 'K4' if complete else 'K4-e'
    print(f"{label}: {len(lifts)} terminal words, {tests} restrictions through size 3")
    triples = [set(), set()]
    counts = set()
    # A previous sum-one coloring supplies the two accumulator pins in
    # the colorable case. In the K4 case use an easy coloring instead.
    before = lifts[0, 1, 2, 1 if complete else 0]
    for w in [(0, 1, 2, y) for y in F if (0, 1, 2, y) in lifts]:
        new = lifts[w]
        # Three touched copies in each outer copy. Keep the first row
        # unchanged, then supply one released link for each touched copy.
        path = schedule([(q-1,)] + [(0, 1, 2, q-1)]*(r-1),
                        [(0, r-1, i) for i in F])
        assert path and path[0] == q-1
        colors = [w + before[4:] if i in F else new for i in range(q)]
        assert all(w == f[:4] for f in colors)
        e_types = Counter()
        n = 4 + q*(g.n-4) + 3

        def add_edges(edges, f, mult=1):
            for a, b in edges:
                assert f[a] != f[b]
                e_types[f[a], f[b]] += mult

        add_edges([(0, 1), (0, 2), (1, 2)], (0, 1, 2))
        rows = [row.complete([0, 1, 2] + [0]*i + [1]*(q-1-i)) for i in path]
        for f in rows:
            n += len(f)-3
            add_edges(row.edges, f)
        links = Counter()
        observed = []
        for i, f in enumerate(colors):
            for a, b in g.edges:
                # The first edge at terminal i supplies the observed switch
                # inside a link. The switch is on the edge from d to the first
                # triangle helper in the link implication.
                record = i in F and a == i and len(observed) == i
                u = f[a]
                for j, bits in enumerate(rows):
                    left = 0 if i == 0 else bits[2+i]
                    right = 1 if i == q-1 else bits[3+i]
                    v = (f[b]+1) % 3 if u == f[b] and left != right else u
                    key = (u, v, left, right)
                    links[key] += 1
                    if record and j == 0:
                        word = table[key]
                        h, k = link.edges[3]
                        assert set((h, k)) == {4, 6}
                        inside = switch[0, 0, word[h], word[k]]
                        observed.append(inside[4+i])
                    u = v
                assert u != f[b]
                e_types[u, f[b]] += 1
        assert sum(links.values()) == q*len(g.edges)*r
        for key, mult in links.items():
            n += 17*mult
            add_edges(link.edges, table[key], mult)
        m = sum(e_types.values())
        assert n == 4 + q*(g.n-4) + 3 + r*(3*q-5) + 17*r*q*len(g.edges)
        assert m == 3 + r*(6*q-11) + (35*r+1)*q*len(g.edges)
        # Star (0,0,0,1). A full coloring uses a distinct switch per edge.
        assert proper([(0, 3), (1, 3), (2, 3)], (0, 0, 0, 1))
        order, edges = 8 + 3*(n-4), 3
        for (u, v), mult in e_types.items():
            sw = switch[0, 0, u, v]
            assert sw[:4] == (0, 0, u, v) and proper(SWITCH, sw)
            order += 3*mult*9
            edges += 3*mult*len(SWITCH)
        assert (order, edges) == (8+3*(n-4)+27*m, 3+60*m)
        counts.add((order, edges))
        assert len(observed) == 3
        triples[0].add(tuple(observed))
        triples[1].add((colors[0][4], colors[0][6], observed[1]))
    assert len(counts) == 1 and all(len(s) == 1 for s in triples)
    if not complete:
        assert next(iter(triples[1]))[:2] == (0, 1)
    n, m = counts.pop()
    print(f"{label}: N={n}, edges={m}, sums={1 if complete else 3}, "
          f"fixed triples={tuple(next(iter(s)) for s in triples)}")


def check_partial_source(table):
    """Test the local-record step on K4, which has no global source coloring.

    Use a sum-one word to define the tables, fill unused entries arbitrarily,
    and keep the modules of all visible source edges. Change one of the four
    terminals. Release the touched copy at a single row. The visible chains
    away from the changed terminal must all stay constant.
    """
    g, lifts = base(True)
    cases = visible_edges = 0
    for s in range(4):
        for scope in combinations(range(4), s):
            for values in product(F, repeat=s):
                if len(set(values)) < s:
                    continue
                source = dict(zip(scope, values))
                # x1=1, y1=x2=y2=0, s0=0, s1=s2=1, both helpers=2.
                f = [1, 0, 0, 0, 0, 1, 1, 2, 2] + [source.get(i, 0) for i in range(4)]
                visible = set(range(9)) | {9+i for i in scope}
                for a, b, c in g.triangles:
                    if {a, b, c} <= visible:
                        x, y = next((x, y) for x, y in product(F, repeat=2)
                                    if len({x, y, f[c]}) == 3 and x != f[a] and y != f[b])
                        visible.update([len(f), len(f)+1])
                        f.extend([x, y])
                    else:
                        f.extend([0, 0])
                assert len(f) == g.n and not proper(g.edges, f)
                for omitted in range(4):
                    data = f.copy()
                    data[omitted] = (f[omitted] - (-1)**omitted) % 3
                    assert tuple(data[:4]) in lifts
                    # In copy 0 use labels 24 on rows 0..22 and 0 on row 23.
                    for a, b in g.edges:
                        u, v = data[a], data[b]
                        last = (v+1) % 3 if u == v else u
                        assert (u, u, 0, 0) in table and (u, last, 0, 1) in table
                        assert last != v
                        if {a, b} <= visible and omitted not in (a, b):
                            assert u == last == f[a] and v == f[b]
                            visible_edges += 1
                    cases += 1
    print(f"K4 partial source: {cases} repairs, {visible_edges} visible edges retained")



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    switch_table, link_graph, link_table = gadgets()
    check_rows()
    check_schedules()
    move_records(link_table)
    check_partial_source(link_table)
    for is_complete in (False, True):
        example(is_complete, switch_table, link_graph, link_table)

