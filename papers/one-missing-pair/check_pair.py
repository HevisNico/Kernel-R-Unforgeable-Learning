"""Finite checks for One missing pair in a 3-coloring. Python 3.10+.

The switch, selector and logic checks are from Kernel R, Uniform marginals
of proper 3-colorings (62d9e4c). The sampling checks are from The rank of
the pairwise closure (d8fb8a8). New checks start at the moment problem.
"""
from fractions import Fraction as Q
from math import comb, lcm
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


# The moment problem. All errors, masses and comparisons are exact.
def lagrange(nodes, z):
    return [prod(Q(z-y, x-y) for y in nodes if y != x) for x in nodes]


def certificate(k, t):
    """Primal approximant and a pair of probability laws on the split sizes."""
    grid = [j*(k-j) for j in range(k//2+1)]
    r = t//2
    if r >= len(grid)-1:
        return Q(0), None, None
    costs = []
    for I in combinations(range(1, len(grid)), r+1):
        nodes = [grid[j] for j in I]
        weights = lagrange(nodes, 0)
        costs.append((sum(map(abs, weights)), I, nodes, weights))
    cost, I, nodes, weights = min(costs)
    error = 1/(1+cost)
    # Check every grid point, including those outside the selected nodes.
    for j, x in enumerate(grid):
        value = sum((1 if w > 0 else -1)*v
                    for w, v in zip(weights, lagrange(nodes, x)))
        assert abs(error*value-int(j == 0)) <= error
    signed = [2*error] + [Q(0)]*(len(grid)-1)
    for j, w in zip(I, weights):
        signed[j] = -2*error*w
    P, R = [[max(Q(0), sgn*v) for v in signed] for sgn in (-1, 1)]
    assert sum(P) == sum(R) == 1 and P[0] == 0 and R[0] == 2*error
    for d in range(r+1):
        assert sum(v*x**d for x, v in zip(grid, signed)) == 0
    return error, P, R


def test_errors():
    count = 0
    for k in range(1, 23):
        for t in range(2, k+3):
            e, P, R = certificate(k, t)
            assert (e == 0) == (t//2 >= k//2)
            if t in (2, 3) and k >= 2:
                assert e == Q(1, 2)*(1-Q(k-1, k*k//4))
            if k == 2*(t//2)+2:
                assert e == Q(1, 2**(k-1))
            if P:
                # The exact law of a fixed s-position binary word with l ones.
                def chance(law, s, l):
                    return sum(v*(comb(k-s, j-l) if j >= l else 0) / comb(k, j)
                               for i, v in enumerate(law) for j in (i, k-i))/2
                for s in range(t+1):
                    for l in range(s+1):
                        assert chance(P, s, l) == chance(R, s, l)
            count += 1
    print(f"minimax: {count} parameter pairs through k=22")
    for t in (2, 4, 6):
        print(f"  t={t}, k=4..10:", ' '.join(str(certificate(k, t)[0])
                                            for k in range(4, 11)))


def words(k):
    for w in product(F, repeat=k):
        if len(set(w)) < 3:
            yield w


def law_on_words(k, law):
    def split(w):
        return 0 if len(set(w)) == 1 else min(w.count(x) for x in set(w))
    sizes = Counter(map(split, words(k)))
    return {w: law[split(w)]/sizes[split(w)] for w in words(k) if law[split(w)]}


def entries(k, t, mix):
    e, P, R = certificate(k, t)
    other = {w for w in words(k) if len(set(w)) == 2}
    rates = {}
    for branch, base in enumerate((P, R)):
        vals = law_on_words(k, base)
        for w in set(vals) | other:
            rho = (1-mix)*vals.get(w, 0) + mix*int(w in other)/len(other)
            if rho:
                rates[branch, w] = rho / (3-len(set(w)))**2
    M = lcm(*(x.denominator for x in rates.values()))
    counts = {key: int(M*val) for key, val in rates.items()}
    return M, counts, e*(1-mix)


def endpoint_rows(counts):
    rows = [Counter(), Counter()]
    for (branch, w), n in counts.items():
        available = set(F)-set(w)
        for c, d in product(available, repeat=2):
            rows[branch][w+(c, d)] += n
    return rows


def projections(rows, view):
    counts = Counter()
    for x, n in rows.items():
        counts[tuple(x[i] for i in view)] += n
    return counts


def test_views(k, t, mix):
    M, counts, gap = entries(k, t, mix)
    easy, other = endpoint_rows(counts)
    assert sum(easy.values()) == sum(other.values()) == M
    assert all(x[-1] == x[-2] and len(set(x[:k])) == 2 for x in easy)
    assert Q(sum(n for x, n in other.items() if x[-2] != x[-1]), M) == gap
    assert rank(easy) == k+1 and rank(list(easy)+list(other)) == k+2
    views = 0
    for s in range(1, t+1):
        for view in combinations(range(k+2), s):
            if k in view and k+1 in view:
                continue
            assert projections(easy, view) == projections(other, view)
            views += 1
    print(f"views: k={k}, t={t}, mix={mix}, {views} matched, "
          f"completions per branch {M}, separation {gap}")
    return easy, other, M


def test_four():
    easy, other, M = test_views(4, 3, Q(0))
    assert M == 48
    assert Counter({w: n for w, n in easy.items()}) == Counter(
        {x: 2 for x in easy if sorted(Counter(x[:4]).values()) == [1, 3]})
    for name, edges in [('K4-e', list(combinations(range(4), 2))[:-1]),
                        ('K4', list(combinations(range(4), 2)))]:
        total = Counter()
        mult = []
        for b, rows in enumerate((easy, other)):
            copies = sum(all((1-b)*v == 0 for v in f) and
                         all((f[u]-f[v])**2 % 3 == b for u, v in edges)
                         for f in product(F, repeat=4))
            mult.append(copies)
            if copies:
                total.update({x: copies*n for x, n in rows.items()})
        bad = sum(n for x, n in total.items() if x[-1] != x[-2])
        p = Q(bad, sum(total.values()))
        assert p == Q(mult[1], 8*(1+mult[1]))
        assert (p, rank(total)) == ((Q(3, 28), 6) if name == 'K4-e' else (0, 5))
        assert mult[0] == 1
        print(f"{name}: Z={mult[1]}, separating {bad}/{sum(total.values())}, "
              f"p={p}, terminal and endpoint rank {rank(total)}")


def test_local_repairs():
    # Partial observations that occur in a fixed monochromatic hard word.
    # A missing endpoint must remain unobserved, even if all others are pinned.
    easy, hard = endpoint_rows(entries(4, 3, Q(0))[1])
    changes = 0
    for w in hard:
        if w[-2] == w[-1]:
            continue
        for s in (1, 2, 3):
            for view in combinations(range(6), s):
                if 4 in view and 5 in view:
                    continue
                assert any(all(z[i] == w[i] for i in view) for z in easy)
                changes += 1
    print(f"terminal repairs: {changes} views of separating words")


def test_support_boundary():
    for k in range(3, 9):
        # Branch 0 uses both colors. Branch 1 uses constant words.
        easy = [w+(c, c) for w in words(k) if len(set(w)) == 2
                for c in set(F)-set(w)]
        hard = [(a,)*k+(c, d) for a, c, d in product(F, repeat=3)
                if c != a and d != a]
        assert rank(easy) == k+1 and rank(easy+hard) == k+2
        # Maximal allowed views at t=k-1 suffice by projection.
        views = 0
        for view in combinations(range(k+2), k-1):
            if k in view and k+1 in view:
                continue
            assert set(hist(hard, view)) <= set(hist(easy, view))
            views += 1
        assert set(hist(hard, range(k))).isdisjoint(hist(easy, range(k)))
        assert any(Q(v, len(easy)) != Q(hist(hard, (0, 1))[x], len(hard))
                   for x, v in hist(easy, (0, 1)).items())
        print(f"support: k={k}, t={k-1}, {views} maximal views, "
              "pair frequencies differ")


def test_small_graphs():
    # On vertices 0..4 choose every simple graph. Add nonadjacent twins
    # 5,6 with the common neighborhood 0..k-1. Enumerate the actual rows.
    edges = list(combinations(range(5), 2))
    n = legal = forced = total_rows = 0
    base = [(w, sum(1 << i for i, (a, b) in enumerate(edges) if w[a] == w[b]))
            for w in product(F, repeat=5)]
    for k in range(1, 6):
        e = certificate(k, 2)[0]
        for mask in range(1 << len(edges)):
            n += 1
            total = neq = mono = moments = 0
            for w, forbidden in base:
                if forbidden & mask:
                    continue
                choices = set(F)-set(w[:k])
                y = sum(a != b for a, b in combinations(w[:k], 2))
                for c, d in product(choices, repeat=2):
                    total += 1
                    neq += c != d
                    mono += len(set(w[:k])) == 1
                    moments += y
            if not total:
                continue
            legal += 1
            total_rows += total
            forced += neq == 0
            assert mono == 2*neq
            # At t=2, q(y)=1-E-y/floor(k^2/4) for k>=2.
            estimate = (1-e-Q(moments, total*(k*k//4)))/2 if k >= 2 else Q(1, 2)
            assert abs(estimate-Q(neq, total)) <= e/2
            if k == 3:
                assert Q(neq, total) == Q(1, 2)-Q(moments, 4*total)
    print(f"twin graphs: {n} tested, {legal} colorable, {forced} forced, "
          f"{total_rows} proper colorings")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test_errors()
    test_four()
    test_views(5, 3, Q(1, 10))
    test_views(6, 5, Q(1, 10))
    test_views(8, 4, Q(1, 10))
    test_local_repairs()
    test_support_boundary()
    test_small_graphs()
    test_logic()
    test_selector()
    test_switch()
    test_sampling()
