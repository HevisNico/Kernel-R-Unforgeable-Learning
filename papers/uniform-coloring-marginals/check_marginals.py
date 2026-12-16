"""Finite checks for Uniform marginals of proper 3-colorings.

Python 3.10+ standard library. Run with assertions enabled.
Enumerate small graphs from edges and combine counts by multiplication.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from random import Random

F = range(3)
SELECTOR = ([(i, 3) for i in F] +
            [(4+i, 4+(i+1) % 5) for i in range(5)] +
            [(4+i, j) for i, j in enumerate((0, 1, 0, 1, 2))])

PIECES = (
    (
        (0, 10), (0, 11), (1, 8), (1, 9), (1, 12), (2, 7), (2, 9),
        (3, 4), (3, 12), (4, 5), (4, 8), (4, 10), (5, 6), (5, 9),
        (5, 11), (6, 7), (6, 10), (6, 12), (7, 8), (7, 11),
    ),
    (
        (2, 4), (3, 4),
    ),
    (
        (0, 5), (0, 7), (2, 6), (3, 5), (4, 5), (4, 7), (5, 6),
        (6, 7),
    ),
    (
        (0, 5), (1, 6), (3, 4), (3, 6), (4, 5), (5, 6),
    ),
    (
        (0, 5), (2, 4), (2, 6), (3, 5), (4, 5), (5, 6),
    ),
    (
        (0, 6), (0, 7), (0, 8), (1, 4), (3, 6), (3, 7), (3, 8),
        (4, 5), (4, 6), (5, 7), (5, 8),
    ),
    (
        (0, 5), (1, 4), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9),
        (4, 5), (4, 7), (4, 8), (5, 6), (5, 9), (6, 8),
    ),
)

def order(edges):
    return max(max(u, v) for u, v in edges) + 1


def colorings(edges, triangle_free=True):
    n = order(edges)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and u not in adj[v]
        assert not triangle_free or not adj[u] & adj[v]
        adj[u].add(v)
        adj[v].add(u)
    colors = [-1]*n

    def visit(left):
        if not left:
            yield tuple(colors)
            return
        i = max(left, key=lambda x: (len(adj[x] - left), len(adj[x]), -x))
        for c in sorted(set(F) - {colors[u] for u in adj[i]}):
            colors[i] = c
            yield from visit(left - {i})
        colors[i] = -1

    yield from visit(set(range(n)))


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            x = v[i]
            if x % 3:
                if i not in pivots:
                    pivots[i] = [(x*y) % 3 for y in v]
                    break
                v = [(a-x*b) % 3 for a, b in zip(v, pivots[i])]
    return len(pivots)


def nonedges(edges, rows, first):
    graph = {tuple(sorted(e)) for e in edges}
    for i in range(first, order(edges)):
        for j in range(i):
            if (j, i) not in graph:
                assert any(f[i] == f[j] for f in rows)


def test_selector():
    rows = list(colorings(SELECTOR))
    assert len(rows) == 84 and rank(rows) == 9
    nonedges(SELECTOR, rows, 0)
    active = Counter()
    for f in rows:
        selected = [i for i in F if f[i] == f[(i+1) % 3]]
        assert len(selected) == 1
        active[selected[0]] += 1
    assert {f[:4] for f in rows} == {
        (a, b, c, h) for a, b, c, h in product(F, repeat=4)
        if h not in (a, b, c) and len({a, b, c}) == 2}
    for i in F:
        for j in range(4, 9):
            assert any(f[3] == f[j] and f[i] != f[(i+1) % 3] for f in rows)
    print("selector: 84 colorings, rank 9, active counts", [active[i] for i in F])


def check_piece(edges):
    assert all(max(i, j) >= 4 for i, j in edges)
    blocks = defaultdict(list)
    for f in colorings(edges):
        blocks[f[:4]].append(f)
    off = [f for k, block in blocks.items() if k[:2] == (0, 1) for f in block]
    assert all(blocks[0, 1, a, b] for a, b in product(F, repeat=2))
    changes = [[(u-v) % 3 for u, v in zip(f[4:], block[0][4:])]
               for k, block in blocks.items() if k[:2] == (0, 1) for f in block[1:]]
    assert rank(changes) == order(edges)-4
    nonedges(edges, off, 4)
    for j in range(4, order(edges)):
        values = {w[j] for w in off}
        assert 2 in values and len(values) >= 2
    return blocks


def test_switch():
    orientations = []
    options = []
    for edges in PIECES:
        blocks = check_piece(edges)
        for left, right in product((False, True), repeat=2):
            idx = (int(left), 1-int(left), 2+int(right), 3-int(right))
            oriented = {b: blocks[tuple(b[i] for i in idx)]
                        for b in product(F, repeat=4)}
            g = len(orientations)
            orientations.append(oriented)
            for j in range(4, order(edges)):
                table = {(a, b): {f[j] for f in oriented[0, 1, a, b]}
                         for a, b in product(F, repeat=2)}
                options.append((g, j, table))
    n = 4+len(options)
    m = 4*sum(map(len, PIECES))
    assert (n, m) == (128, 264)
    for b in product(F, repeat=4):
        count = prod(len(o[b]) for o in orientations)
        x, y, a, z = b
        expected = 4299816960000 if x != y else 25600000000 if a != z else 0
        assert count == expected
    print(f"switch: {n} vertices, {m} edges, 81 boundaries, off rank {n-4}")
    print("  active unequal 25600000000, active equal 0, inactive 4299816960000")

    # Different pieces of one switch use exactly the same four inputs.
    both = 0
    for (g, _, a), (h, _, b) in combinations(options, 2):
        if g != h:
            assert any(a[key] & b[key] for key in a)
            both += 1

    # In separate switches there is at most one common data vertex.
    # Bit sets encode possible (shared color, private color) pairs.
    def mask(tab, pos, rev):
        def flip(c):
            return (1-c) % 3 if rev else c
        return sum(1 << bit for bit in {
            3*flip(key[pos])+flip(v) for key, values in tab.items() for v in values})

    one = 0
    arrays = {(pos, rev): [mask(o, pos, rev) for _, _, o in options]
              for pos, rev in product(range(2), repeat=2)}
    for l, r, rev in product(range(2), repeat=3):
        for a, b in product(arrays[l, 0], arrays[r, rev]):
            assert a & b
            one += 1
    print(f"  shared data tests: both {both}, single {one}")


def triangle(x, left, right):
    choices = [(a, b) for a, b in product(F, repeat=2)
               if len({x, a, b}) == 3 and a != left and b != right]
    assert len(choices) == 1
    return choices[0]


def test_logic():
    for x, left, right in product(F, repeat=3):
        if left != right:
            a, b = triangle(x, left, right)
            m = 3-left-right
            assert a == (m if x == right else right)
            assert b == (m if x == left else left)

    # NAND. Fixed palette 0,1,2. Bits x=3 and y=4, negated y=5.
    edges = [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (4, 5)]

    def add_triangle(x, a, b, left, right):
        edges.extend([(x, a), (x, b), (a, b), (left, a), (right, b)])

    add_triangle(3, 6, 7, 0, 1)
    add_triangle(5, 8, 9, 0, 1)
    edges.extend([(7, 10), (8, 10), (4, 10)])
    add_triangle(10, 11, 12, 0, 2)
    add_triangle(11, 13, 14, 2, 1)
    rows = [f for f in colorings(edges, False) if f[:3] == (0, 1, 2)]
    assert len(rows) == 4
    assert {(f[3], f[4], f[10], f[13]) for f in rows} == {
        (0, 0, 1, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 2, 0)}
    print("logic: 18 triangle inputs, NAND has one completion per bit pair")


def grid(demand, free):
    """Last row and column complete an arbitrary upper left rectangle."""
    assert sum(demand) % 3 == 0
    rows = [tuple(row) + (-sum(row) % 3,) for row in free]
    assert all(len(row) == len(demand) for row in rows)
    rows.append(tuple((d - sum(row[j] for row in rows)) % 3
                      for j, d in enumerate(demand)))
    verify_grid(demand, rows)
    return tuple(rows)


def verify_grid(demand, rows):
    assert all(sum(row) % 3 == 0 for row in rows)
    assert tuple(sum(col) % 3 for col in zip(*rows)) == tuple(demand)


def linear_count(view, demand, values):
    """Count 3 x 3 arrays independently via their nine original cells."""
    eqs = []
    for line, total in enumerate((0, 0, 0) + demand):
        eqs.append([int(i == line or j+3 == line)
                    for i, j in product(F, repeat=2)] + [total])
    for line, word in zip(view, values):
        for i, x in enumerate(word):
            cell = 3*line+i if line < 3 else 3*i+line-3
            eqs.append([int(j == cell) for j in range(9)] + [x])
    r = rank([row[:-1] for row in eqs])
    return 0 if rank(eqs) != r else 3**(9-r)


def test_tiny():
    # Keep whole rows or columns, stronger than reading one vertex.
    groups = defaultdict(list)
    cases = checked = 0
    for a, b in product(F, repeat=2):
        demand = (a, b, (-a-b) % 3)
        grids = [grid(demand, [u[:2], u[2:]]) for u in product(F, repeat=4)]
        assert len(set(grids)) == 81
        for size in range(3):
            for view in combinations(range(6), size):
                key = (view, tuple(demand[i-3] for i in view if i >= 3))
                freq = Counter(tuple((g+tuple(zip(*g)))[i] for i in view) for g in grids)
                # All positive entries and the common total suffice to
                # establish the zero entries too. Also test a conflicting row.
                for values, count in freq.items():
                    assert linear_count(view, demand, values) == count
                    checked += 1
                groups[key].append(freq)
                cases += 1
    assert all(all(f == fs[0] for f in fs) for fs in groups.values())
    assert linear_count((0,), (0, 0, 0), [(0, 0, 1)]) == 0
    print(f"linear counting: {checked} positive entries and a conflicting row")
    print(f"tiny grids: 729 fillings, {cases} exact histograms, {len(groups)} groups")


def terms(edges, k, q):
    # A term consists of a coefficient and one or two coordinate indices.
    # First 2k slots are terminals, next q slots share s, then one block per vertex.
    def block(u, j):
        return 2*k+(u+1)*q+j

    result = [[(1 if i % 2 == 0 else -1, (i,)) for i in range(2*k)]
              + [(-1, (block(-1, j),)) for j in range(q)]]
    for u, v in edges:
        result.append([(c, (block(a, i), block(b, j)))
                       for i, j in product(range(q), repeat=2)
                       for c, a, b in [(1, u, u), (1, v, v), (1, u, v), (-1, -1, -1)]])
    return result


def demands(terms_list, word):
    return [tuple(c*prod(word[i] for i in ids) % 3 for c, ids in eq)
            for eq in terms_list]


def share(rng, values, q):
    out = []
    for value in values:
        row = rng.choices(F, k=q-1)
        out.extend(row + [(value-sum(row)) % 3])
    return out


def move(grids, old, new, pivots):
    out = []
    for g, before, after, row in zip(grids, old, new, pivots):
        copy = list(g)
        copy[row] = tuple((v+y-x) % 3 for v, x, y in zip(copy[row], before, after))
        verify_grid(after, copy)
        out.append(tuple(copy))
    return out


def test_coupling():
    rng = Random(113)
    k, t = 2, 3
    q, r = 4*t+1, 2*t+1
    edges = list(combinations(range(3), 2))
    eqs = terms(edges, k, q)
    runs = 0
    for s in F:
        for new_s in F:
            for _ in range(16):
                visible = set(rng.sample(range(2*k), t))
                avoid = next(i for i in range(2*k) if i not in visible)
                word = rng.choices(F, k=2*k)
                word[avoid] = (word[avoid]+(-1)**avoid *
                               (s-sum(word[::2])+sum(word[1::2]))) % 3

                def source(c):
                    return rng.sample(list(F), 3) if c else [rng.randrange(3)]*3

                initial = [s] + source(s)
                target = [new_s] + source(new_s)
                word += share(rng, initial, q)
                d = demands(eqs, word)
                grids = [grid(dem, [rng.choices(F, k=len(dem)-1) for _ in range(r-1)])
                         for dem in d]
                # Up to two positions exposed by each observed switch.
                columns, rows, marked = set(), set(), set()
                for _ in range(2*t):
                    eq = rng.randrange(len(eqs))
                    if rng.randrange(2):
                        rows.add((eq, rng.randrange(r)))
                    else:
                        j = rng.randrange(2*k if eq == 0 else 0, len(eqs[eq]))
                        columns.add((eq, j))
                        marked.update(eqs[eq][j][1])

                changed = word.copy()
                changed[avoid] = (word[avoid]+(-1)**avoid*(new_s-s)) % 3
                for index, (x, y) in enumerate(zip(initial, target)):
                    start = 2*k+index*q
                    p = next(j for j in range(start, start+q) if j not in marked)
                    changed[p] = (word[p]+y-x) % 3
                assert all(changed[i] == word[i] for i in visible | marked)
                new = demands(eqs, changed)
                pivots = [next(i for i in range(r) if (eq, i) not in rows)
                          for eq in range(len(eqs))]
                updated = move(grids, d, new, pivots)
                assert move(updated, new, d, pivots) == grids
                assert all(updated[e][i] == grids[e][i] for e, i in rows)
                for e, j in columns:
                    assert d[e][j] == new[e][j]
                    assert all(x[j] == y[j] for x, y in zip(grids[e], updated[e]))
                runs += 1
    print(f"coupling: {runs} reversible changes on the triangle source, all 9 sum pairs")


def test_counts():
    # Count the normalized assignments before the common graph lift factor.
    edges = list(combinations(range(4), 2))
    for label, graph in [('K4-e', edges[:-1]), ('K4', edges)]:
        counts = Counter()
        for word in product(F, repeat=4):
            s = (word[0]-word[1]+word[2]-word[3]) % 3
            for x in product(F, repeat=4):
                if all(((x[u]-x[v])**2-s*s) % 3 == 0 for u, v in graph):
                    counts[s] += 1
        z = sum(all(x[u] != x[v] for u, v in graph) for x in product(F, repeat=4))
        assert [counts[c] for c in F] == [81, 27*z, 27*z]
        print(label + ": normalized counts by sum", [counts[c] for c in F])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test_logic()
    test_selector()
    test_switch()
    test_tiny()
    test_coupling()
    test_counts()
