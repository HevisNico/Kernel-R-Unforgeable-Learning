"""Finite checks for The rank of the pairwise closure. Python 3.10+.

The selector, switch and local logic checks below are reproduced from
Kernel R, Uniform marginals of proper 3-colorings (commit 62d9e4c).
The code, projection, coset and closure checks are specific to this paper.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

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


# New checks. The sampling routine works one prime at a time.
def reduce_vector(p, vector, basis):
    out = list(vector)
    for i, row in sorted(basis.items()):
        c = out[i]
        if c:
            out = [(x-c*y) % p for x, y in zip(out, row)]
    return tuple(out)


def echelon(p, rows):
    basis = {}
    for row in rows:
        rem = reduce_vector(p, row, basis)
        if any(rem):
            i = next(i for i, x in enumerate(rem) if x)
            inv = pow(rem[i], -1, p)
            basis[i] = tuple(x*inv % p for x in rem)
    return basis


def linear_combinations(p, rows, width):
    for coeff in product(range(p), repeat=len(rows)):
        yield tuple(sum(q*row[j] for q, row in zip(coeff, rows)) % p
                    for j in range(width))


def projection_space(p, n, views):
    """A space projecting fully on each requested set of seed positions."""
    views = sorted({tuple(sorted(set(v))) for v in views if v})
    if not views:
        return {}
    b = max(map(len, views))
    d = b
    while p**d <= len(views)*p**(b-1):
        d += 1
    columns = []
    for i in range(n):
        avoid = set()
        for v in views:
            if i in v:
                earlier = [columns[j] for j in v if j < i]
                avoid.update(linear_combinations(p, earlier, d))
        columns.append(next(c for c in product(range(p), repeat=d) if c not in avoid))
    basis = echelon(p, zip(*columns))
    for v in views:
        assert len(echelon(p, [[row[j] for j in v] for row in basis.values()])) == len(v)
    return basis


def blocks(p, n, space, anchors):
    """One equally sized union of disjoint cosets per stratum."""
    reps = [{reduce_vector(p, a, space) for a in group} for group in anchors]
    count = max(1, max(map(len, reps)))
    free = [j for j in range(n) if j not in space]
    for group in reps:
        for digits in product(range(p), repeat=len(free)):
            if len(group) == count:
                break
            v = [0]*n
            for j, x in zip(free, digits):
                v[j] = x
            group.add(tuple(v))
        assert len(group) == count
    inside = list(linear_combinations(p, list(space.values()), n))
    return [[tuple((a+b) % p for a, b in zip(x, y))
             for x in sorted(group) for y in inside] for group in reps]


def hist(rows, v):
    return Counter(tuple(row[i] for i in v) for row in rows)


def test_sampling():
    for prime in (2, 3, 5):
        n = 9
        # The input to each output is a pair of adjacent random digits.
        deps = [{j, (j+1) % n} for j in range(n)]
        views = [tuple(sorted(x | y)) for x, y in combinations(deps, 2)]
        space = projection_space(prime, n, views)
        axes = [tuple(int(i == j) for j in range(n)) for i in range(n)]
        anchors = [axes, [axes[0]], []]
        samples = blocks(prime, n, space, anchors)
        assert len({len(s) for s in samples}) == 1
        for rows, group in zip(samples, anchors):
            assert len(set(rows)) == len(rows) and set(group) <= set(rows)
            for view in views:
                h = hist(rows, view)
                assert len(h) == prime**len(view) and len(set(h.values())) == 1
        assert len(echelon(prime, samples[0])) == n
        # The linear space before retaining any prescribed rows has smaller rank.
        assert len(space) < n
        print(f"prime {prime}: space dimension {len(space)}, "
              f"{len(samples[0])} distinct rows per stratum out of {prime**n}")


def test_code():
    # A six-column example with two independent equations of weight >= 4.
    c = [(1, 1, 2, 2, 0, 0), (0, 0, 1, 2, 1, 2)]
    p = [(1, 1, 1, 1, 1, 1), (0, 0, 0, 0, 1, 1),
         (0, 0, 1, 2, 0, 2), (0, 1, 0, 1, 0, 2)]
    code = set(linear_combinations(3, c, 6))
    assert len(code) == 9
    assert min(sum(x != 0 for x in w) for w in code if any(w)) == 4
    a = set(linear_combinations(3, p, 6))
    assert len(a) == 81 and (1,)*6 in a

    def syndrome(w):
        return tuple(sum(x*y for x, y in zip(w, row)) % 3 for row in c)

    all_words = list(product(F, repeat=6))
    cosets = defaultdict(list)
    for w in all_words:
        cosets[syndrome(w)].append(w)
    assert a == set(cosets[0, 0])
    for group in cosets.values():
        for view in combinations(range(6), 3):
            assert hist(group, view) == Counter({x: 3 for x in product(F, repeat=3)})

    # Count the source assignments w = P^T y + b z by terminal word.
    effects = {}
    for b in F:
        effects[b] = Counter(tuple((x+b*y) % 3 for x, y in zip(u, z))
                             for u, z in product(a, all_words))
        assert sum(effects[b].values()) == 3**10
    for name, edges in [('K4-e', list(combinations(range(4), 2))[:-1]),
                        ('K4', list(combinations(range(4), 2)))]:
        counts = Counter()
        for b in F:
            mult = sum(all(((x[u]-x[v])**2-b*b) % 3 == 0 for u, v in edges)
                       for x in product(F, repeat=4))
            counts.update({w: mult*m for w, m in effects[b].items()})
        support = [w for w in all_words if counts[w]]
        total = sum(counts.values())
        mass = sum(counts[w] for w in a)
        assert (mass*5*9 == total*13 if name == 'K4-e' else mass == total)
        assert rank(support) == (6 if name == 'K4-e' else 4)
        print(f"{name}: {len(support)} terminal words, rank {rank(support)}, "
              f"inside the supplied span {mass}/{total}")
    print("code: 9 cosets, 180 exactly uniform triple tables, distance 4")
    # For every syndrome, the same observations of up to three terminals
    # are available under the easy assignment. Check all repairs at size 3.
    easy = {view: {tuple(w[j] for j in view): w for w in a}
            for view in combinations(range(6), 3)}
    repairs = 0
    for w in all_words:
        for view, choices in easy.items():
            repaired = choices[tuple(w[j] for j in view)]
            assert syndrome(repaired) == (0, 0)
            assert all(repaired[j] == w[j] for j in view)
            repairs += 1
    print(f"terminal repairs: {repairs} words with a preserved triple")
    return sorted(a)


def pair_join(rows):
    n = len(rows[0])
    pairs = {(i, j): set(hist(rows, (i, j))) for i, j in combinations(range(n), 2)}
    return [w for w in product(F, repeat=n)
            if all((w[i], w[j]) in accepted for (i, j), accepted in pairs.items())]


def test_pairs(a):
    # A strict sample with no rank increase. A nonlinear final coordinate
    # supplies a sixth independent column while preserving every triple.
    stable = [(x, y, z, u, v, (x+y+z+u*v) % 3)
              for x, y, z, u, v in product(F, repeat=5)]
    for name, rows in [('gain', a), ('stable', stable)]:
        joined = pair_join(rows)
        assert len(set(rows)) == len(rows) < len(joined) == 3**6
        assert rank(rows) == (4 if name == 'gain' else 6)
        for j in range(1, 4):
            for view in combinations(range(6), j):
                left, right = hist(rows, view), hist(joined, view)
                assert all(left[w]*len(joined) == right[w]*len(rows)
                           for w in product(F, repeat=j))
        # Test the real second-moment argument exactly, using integer sums.
        assert all(sum(x) == len(rows) for x in zip(*rows))
        for i, j in product(range(6), repeat=2):
            moment = sum((x[i]-1)*(x[j]-1) for x in rows)
            assert 3*moment == (2*len(rows) if i == j else 0)
        print(f"pair closure ({name}): {len(rows)} to {len(joined)} rows, "
              f"rank {rank(rows)} to {rank(joined)}")


def test_constants():
    # sqrt(2) < 99/70. Bound the lazy walk and the local Hamming ball.
    assert 2*70**2 < 99**2
    assert 32*(8*70+5*99)**64 < (16*70)**64
    assert 17**16 * 32 < 16**16 * 3**6
    assert 2**16 * 5**8 == 25600000000
    assert 2**20 * 3**8 * 5**4 == 4299816960000


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test_constants()
    test_logic()
    test_selector()
    test_switch()
    test_sampling()
    test_pairs(test_code())
