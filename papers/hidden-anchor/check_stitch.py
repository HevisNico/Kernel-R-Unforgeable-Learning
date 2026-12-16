"""Finite checks for The cost of stitching three resets. Python 3.10+.

The selector, switch and gate specifications and their enumeration below
are adapted from ../uniform-coloring-marginals/check_marginals.py.
Run with assertions enabled. All probability checks use exact arithmetic.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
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

    private = 0
    for edges in PIECES:
        blocks = check_piece(edges)
        for left, right in product((False, True), repeat=2):
            idx = (int(left), 1-int(left), 2+int(right), 3-int(right))
            orientations.append({b: len(blocks[tuple(b[i] for i in idx)])
                                 for b in product(F, repeat=4)})
            private += order(edges)-4
    assert private == 124 and 4*sum(map(len, PIECES)) == 264
    for b in product(F, repeat=4):
        count = prod(o[b] for o in orientations)
        x, y, a, z = b
        expected = 2**20*3**8*5**4 if x != y else 2**16*5**8 if a != z else 0
        assert count == expected
    print("switch: 81 boundaries, counts 0 / 25600000000 / 4299816960000, off rank 124")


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


def terms(edges, q):
    # A term consists of a coefficient and one or two coordinate indices.
    # First three slots are terminals, next q slots share s, then one block per vertex.
    def block(u, j):
        return 3+(u+1)*q+j

    result = [[(1, (i,)) for i in F]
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


def test_arrays():
    """Change one terminal, keeping the other two fixed. Move one share per block."""
    rng = Random(107)
    equations = terms([(0, 1)], 9)
    cases = 0
    for xyz in product(F, repeat=3):
        t = sum(xyz) % 3
        for u, v in product(F, repeat=2):
            word = list(xyz) + share(rng, (t, u, v), 9)
            before = demands(equations, word)
            legal = (u-v)**2 % 3 == t*t % 3
            assert all(sum(d) % 3 == 0 for d in before) == legal
            if not legal:
                continue
            grids = [grid(d, [rng.choices(F, k=len(d)-1) for _ in range(4)])
                     for d in before]
            for i, dt in product(F, (1, 2)):
                other = word.copy()
                other[i] = (other[i]+dt) % 3
                target = (t+dt) % 3
                start = rng.choice(F)
                untouched = set()
                for j, (old, new) in enumerate(zip((t, u, v),
                                                   (target, start, (start+target) % 3))):
                    slots = list(range(3+9*j, 12+9*j))
                    pivot = slots.pop(rng.randrange(9))
                    untouched.update(slots)
                    other[pivot] = (word[pivot]+new-old) % 3
                after = demands(equations, other)
                pivots = [rng.randrange(5) for _ in grids]
                moved = move(grids, before, after, pivots)
                assert move(moved, after, before, pivots) == grids
                for k, (old, new) in enumerate(zip(grids, moved)):
                    assert all(old[r] == new[r] for r in range(5) if r != pivots[k])
                    for j, (_, args) in enumerate(equations[k]):
                        if set(args) <= untouched | (set(F)-{i}):
                            assert all(a[j] == b[j] for a, b in zip(old, new))
                cases += 1
    print(f"share arrays: {cases} reversible changes on the one-edge source")


def pair_data(law, n):
    """Agreement counts and phase correlations for all pairs."""
    total = sum(law.values())
    agree = {}
    for i, j in combinations(range(n), 2):
        agree[i, j] = agree[j, i] = sum(w for f, w in law.items() if f[i] == f[j])
    for i in range(n):
        agree[i, i] = total
    g = {ij: Q(3*c-total, 2*total) for ij, c in agree.items()}
    return agree, g


def zero_counts(law, n, z):
    out = {}
    for a in range(n):
        for b in range(a+1):
            out[a, b] = out[b, a] = sum(w for f, w in law.items()
                                        if (f[a]+f[b]+f[z]) % 3 == 0)
    return out


def direct(law, n, x, y, z):
    """Count accepted and successful blocks without characters or moment bounds."""
    def counts(i, j):
        table = Counter()
        for f, w in law.items():
            table[f[i], f[j]] += w
        return table

    first = [counts(a, x) for a in range(n)]
    second = [counts(b, y) for b in range(n)]
    success = accepted = 0
    for a, b in product(range(n), repeat=2):
        last = Counter()
        for f, w in law.items():
            last[(f[a]+f[b]) % 3, f[z]] += w
        for (u, r), c in first[a].items():
            for (v, s), d in second[b].items():
                t = (u+v) % 3
                accepted += c*d*sum(last[t, k] for k in F)
                success += c*d*last[t, (-r-s) % 3]
    assert 3*accepted == n*n*sum(law.values())**3
    return Q(success, accepted)


def midpoint(n, x, y, z, agree, g, zero=None):
    total = agree[x, x]
    p = [abs(g[x, i]) for i in range(n)]
    h = [abs(g[y, i]) for i in range(n)]
    assert all(r+s <= 1 for r, s in zip(p, h)) and p[z] == h[z] == 0
    exact = mid = Q(1, 3)
    radius = w_sum = 0
    for a, b in product(range(n), repeat=2):
        pairs = (agree[a, b], agree[a, z], agree[b, z])
        s = sum(pairs)
        low = 1-Q(s, total)+3*max(0, Q(s-total, 2*total))
        high = 1-Q(s, total)+3*Q(min(pairs), total)
        assert high-low <= 1-abs(g[a, b])
        coef = g[x, a]*g[y, b]/n**2
        mid += coef*((high+low)/2-Q(1, 3))
        if zero is not None:
            q = Q(zero[a, b], total)
            assert low <= q <= high
            exact += coef*(q-Q(1, 3))
        radius += abs(coef)*(high-low)/2
        w_sum += p[a]*h[b]*abs(g[a, b])
    if zero is not None:
        assert abs(mid-exact) <= radius
    assert radius <= (sum(p)*sum(h)-w_sum)/(2*n**2)
    assert radius <= Q((n-1)**2, 8*n**2)
    cover = {i for i in range(n) if max(p[i], h[i]) <= Q(15, 16)}
    return mid, radius, cover, exact if zero is not None else None


def count_extensions(n, edges, cover, pins):
    """Cover enumeration with optional fixed colors, independent of graph enumeration."""
    assert all(u in cover or v in cover for u, v in edges)
    total = 0
    for c in product(F, repeat=len(cover)):
        assigned = dict(zip(sorted(cover), c))
        if any(assigned[i] != pins[i] for i in cover & pins.keys()):
            continue
        if any(assigned[u] == assigned[v] for u, v in edges if {u, v} <= cover):
            continue
        lists = {i: {pins[i]} if i in pins else set(F) for i in set(range(n))-cover}
        for u, v in edges:
            if u in lists:
                lists[u].discard(assigned[v])
            if v in lists:
                lists[v].discard(assigned[u])
        total += prod(map(len, lists.values()))
    return total


def predict(rows, x, y, z, gain=Q(0)):
    """Return (estimate, certified radius) on promised tables, Section 4.

    Use distinct ternary tuples, zero-based indices and a rational gain in
    [0, 1/8]. The exact fallback can take exponential time. The promises
    about the uniform closure law are assumed.
    """
    gain = Q(gain)
    if not 0 <= gain <= Q(1, 8):
        raise ValueError("Gain must lie between 0 and 1/8.")
    law = Counter(rows)
    n = len(next(iter(law)))
    agree, g = pair_data(law, n)
    mid, radius, cover, _ = midpoint(n, x, y, z, agree, g)
    if radius <= Q(1, 8)-gain:
        return mid, radius
    # The same set is a cover at every gain. Above the small-gain cutoff
    # its trivial size bound n is already O(gain*n).
    edges = [(i, j) for i, j in combinations(range(n), 2) if agree[i, j] == 0]
    total = count_extensions(n, edges, cover, {})
    result = Q(1, 3)
    for a, b in product(range(n), repeat=2):
        coef = g[x, a]*g[y, b]/n**2
        if not coef:
            continue
        indices = sorted({a, b, z})
        good = 0
        for colors in product(F, repeat=len(indices)):
            fixed = dict(zip(indices, colors))
            if (fixed[a]+fixed[b]+fixed[z]) % 3 == 0:
                good += count_extensions(n, edges, cover, fixed)
        result += coef*(Q(good, total)-Q(1, 3))
    return result, Q(0)


def test_prediction():
    # Three disjoint edges, one queried terminal in each component.
    law = {f: 1 for f in product(F, repeat=6) if all(f[i] != f[i+3] for i in F)}
    table = [f for f in law if sum(f[:3]) % 3 == 0]
    assert rank(table) == 5 and len(table) == 72 and len(law) == 216
    for i, j in combinations(range(6), 2):
        assert Counter((f[i], f[j]) for f in table*3) == Counter((f[i], f[j]) for f in law)
        assert len({(f[i], f[j]) for f in table}) == (6 if j == i+3 else 9)
    target = direct(law, 6, 0, 1, 2)
    mid, radius = predict(table, 0, 1, 2)
    assert 0 < radius <= Q(1, 8) and abs(mid-target) <= radius
    assert predict(table, 0, 1, 2, Q(1, 8)) == (target, 0)
    print(f"promised input: 72 rows, midpoint {mid}, radius {radius}, exact {target}")


def test_graphs():
    graphs = choices = pins = 0
    for n in range(3, 6):
        pairs = list(combinations(range(n), 2))
        words = list(product(F, repeat=n))
        for mask in range(2**len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask >> j & 1]
            law = {f: 1 for f in words if all(f[i] != f[j] for i, j in edges)}
            graphs += 1
            if not law:
                continue
            agree, g = pair_data(law, n)
            for x, y, z in combinations(range(n), 3):
                if g[x, y] or g[x, z] or g[y, z]:
                    continue
                choices += 1
                zero = zero_counts(law, n, z)
                _, _, cover, value = midpoint(n, x, y, z, agree, g, zero)
                assert direct(law, n, x, y, z) == value
                assert count_extensions(n, edges, cover, {}) == len(law)
                for a, b in product(range(n), repeat=2):
                    indices = sorted({a, b, z})
                    good = 0
                    for colors in product(F, repeat=len(indices)):
                        fixed = dict(zip(indices, colors))
                        if (fixed[a]+fixed[b]+fixed[z]) % 3 == 0:
                            good += count_extensions(n, edges, cover, fixed)
                            pins += 1
                    assert good == zero[a, b]
    print(f"graphs: {graphs} labeled graphs, {choices} independent-pair triples, "
          f"{pins} pinned counts")
    for section, expected in [(False, Q(1, 3)), (True, Q(11, 27))]:
        law = {f: 1 for f in product(F, repeat=3) if not section or sum(f) % 3 == 0}
        assert direct(law, 3, 0, 1, 2) == expected
        assert rank(law) == 3-section
    print("three positions: closure 1/3, zero section 11/27")


def projected_arms(ell):
    """Enumerate the guard and output projection, without the graph compiler."""
    size = 2*ell+1
    subsets = list(combinations(range(size), ell+1))
    m = comb(size, ell+1)
    arms = {}
    for root in F:
        words = []
        for guards in product(sorted(set(F)-{root}), repeat=size):
            if sorted(Counter(guards).values()) != [ell, ell+1]:
                continue
            lists = [sorted(set(F)-{guards[i] for i in subset}) for subset in subsets]
            assert sorted(map(len, lists)) == [1]*(m-1)+[2]
            words.extend(guards+output for output in product(*lists))
        assert len(set(words)) == len(words) == 4*m
        for j in range(size, size+m):
            assert sum(w[j] != root for w in words) == 2
        differences = [[(u-v) % 3 for u, v in zip(row, words[0])] for row in words]
        assert rank(differences) == size+m
        arms[root] = words
    return arms


def test_projection():
    # Weight 1 for each zero-sum terminal word. Weight 8 for each other
    # word corresponds to an edge with two extra leaves, after dividing by 3.
    for ell in (1, 2):
        arms = projected_arms(ell)
        size = 2*ell+1
        m = comb(size, ell+1)
        n = 3+2*(size+m)
        all_rows = {(x, y, z)+a+b: 1 if (x+y+z) % 3 == 0 else 8
                    for x, y, z in product(F, repeat=3) for a in arms[x] for b in arms[y]}
        section = {f: w for f, w in all_rows.items() if w == 1}
        assert rank(section) == n-1 and rank(all_rows) == n
        lam = 1-Q(3, 4*m)
        kappa = ((1+Q(size, 4)+m*lam**2)/n)**2
        assert abs(kappa-(m*lam**2/n)**2) <= Q(2*(n-2*m), n)
        baseline = None
        for law, ratio in ((section, 0), (all_rows, 8)):
            # One representative per common translation orbit suffices
            # for agreements and zero sums.
            reps = {f: w for f, w in law.items() if f[0] == 0}
            assert 3*len(reps) == len(law)
            agree, g = pair_data(reps, n)
            if baseline is None:
                baseline = g
            assert baseline == g
            assert all(g[0, i] == lam for i in range(3+size, 3+size+m))
            zero = zero_counts(reps, n, 2)
            _, _, _, predicted = midpoint(n, 0, 1, 2, agree, g, zero)
            if ell == 1:
                assert direct(law, n, 0, 1, 2) == predicted
            theta = Q(1-ratio, 1+2*ratio)
            assert (3*predicted-1)/2 == theta*kappa
            recovered = (3*predicted-1)/(2*kappa)
            assert (1-recovered)/(1+2*recovered) == ratio
        print(f"guard projection: ell={ell}, {len(section)} / {len(all_rows)} rows, "
              f"ranks {n-1} / {n}, kappa={kappa}")


def test_cosets():
    """Tiny digit model. Force every triple to be uniform in each class."""
    for p, n in [(2, 6), (3, 5), (5, 5)]:
        # x_4 = x_0 + ... + x_3 on the first five coordinates of a coset
        classes = defaultdict(list)
        for word in product(range(p), repeat=n):
            classes[(word[4]-sum(word[:4])) % p].append(word)
        retained = []
        for cls, required in enumerate(((0,), (0, 1))):
            selected = list(required)
            selected.extend(t for t in range(p) if t not in required)
            rows = [w for k in selected[:2] for w in classes[k]]
            assert len(set(rows)) == 2*p**(n-1)
            assert all(set(classes[k]) <= set(rows) for k in required)
            for triple in combinations(range(n), 3):
                counts = Counter(tuple(w[i] for i in triple) for w in rows)
                assert len(counts) == p**3 and set(counts.values()) == {2*p**(n-4)}
            retained.extend((cls, w) for w in rows)
        assert len(set(retained)) == 4*p**(n-1)
    print("coset padding: two classes per prime, all triples uniform for 2, 3, 5")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions before running the checks.")
    test_selector()
    test_switch()
    test_logic()
    test_arrays()
    test_graphs()
    test_prediction()
    test_projection()
    test_cosets()
