"""Finite tests for When local counts determine a population. Python 3.10+.

The selector, switch and logic checks are from Kernel R 62d9e4c.
The four-neighbor calculations use the interface from 6c94854.
All arithmetic for counts and semidefiniteness is exact.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random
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


def psd_rank(matrix):
    """Exact Schur complements. Return None if a negative square exists."""
    a = [list(map(Q, row)) for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    assert all(a[i][j] == a[j][i] for i, j in combinations(range(n), 2))
    r = 0
    for i in range(n):
        if a[i][i] < 0:
            return None
        if not a[i][i]:
            if any(a[i][i+1:]):
                return None
            continue
        r += 1
        for j in range(i+1, n):
            if a[j][i]:
                factor = a[j][i]/a[i][i]
                for h in range(i+1, n):
                    a[j][h] -= factor*a[i][h]
    return r


def pair_deck():
    # For 3 binary variables the basis 1, X1, X2, X3 gives the same
    # positivity test as all one-letter pins, by complementation.
    tested = positive = 0
    for M in range(1, 4):
        populations = Counter()
        for rows in combinations_with_replacement(product(range(2), repeat=3), M):
            poles = tuple(sum(col) for col in zip(*rows))
            pairs = tuple(sum(w[i]*w[j] for w in rows)
                          for i, j in combinations(range(3), 2))
            populations[poles, pairs] += 1
        assert max(populations.values()) == 1
        for poles in product(range(M+1), repeat=3):
            ranges = [range(max(0, x+y-M), min(x, y)+1)
                      for x, y in combinations(poles, 2)]
            for pairs in product(*ranges):
                tested += 1
                gram = [[M, *poles]]
                for i, x in enumerate(poles):
                    gram.append([x]+[x*int(i == j) for j in range(3)])
                for (i, j), v in zip(combinations(range(1, 4), 2), pairs):
                    gram[i][j] = gram[j][i] = v
                ok = psd_rank(gram) is not None
                assert ok == ((poles, pairs) in populations)
                positive += ok
    print(f"three binary positions: {tested} consistent tables, "
          f"{positive} PSD, each with a unique integer population")
    # Four fair, pairwise independent bits at mass four would need rank five.
    gram = [[4, 2, 2, 2, 2]] + [[2]+[1+int(i == j) for j in range(4)]
                               for i in range(4)]
    assert psd_rank(gram) == 5
    # Three fair bits with each pair unequal 6/8 of the time. This
    # requires 18 disagreements across eight rows, at most 16 are possible.
    gram = [[8, 4, 4, 4]] + [[4]+[1+3*int(i == j) for j in range(3)]
                             for i in range(3)]
    assert psd_rank(gram) == 3 and 3*6 > 8*2
    print("boundary: rank 5 at mass 4, PSD with no real extension at mass 8")


def reconstruct(n, alphabet, M, count):
    """Read counts only. No original row labels or assignment oracle."""
    found = Counter()
    deepest = 0

    def residual(pin):
        nonlocal deepest
        deepest = max(deepest, len(pin))
        removed = sum(v for w, v in found.items() if all(w[i] == x for i, x in pin))
        return count(pin)-removed

    while sum(found.values()) < M:
        pin = ()
        while True:
            c = residual(pin)
            known = dict(pin)
            for i in range(n):
                if i in known:
                    continue
                choices = [(residual(pin+((i, a),)), a) for a in alphabet]
                assert min(choices)[0] >= 0 and sum(x for x, _ in choices) == c
                pos = [(x, a) for x, a in choices if x]
                if len(pos) == 1:
                    known[i] = pos[0][1]
                else:
                    v, a = min(pos)
                    assert 0 < 2*v <= c
                    pin += ((i, a),)
                    break
            else:
                found[tuple(known[i] for i in range(n))] += c
                break
    return found, deepest


def test_reading():
    rng = Random(119)
    runs = max_depth = 0
    for d in range(1, 6):
        for M in range(1, 2**(d+1)):
            for _ in range(3):
                n = 2*d+1
                pool = [tuple(rng.choices(F, k=n)) for _ in range(1+rng.randrange(M))]
                pop = Counter(rng.choices(pool, k=M))

                def oracle(pin):
                    assert len(pin) <= d+1
                    return sum(v for w, v in pop.items() if all(w[i] == x for i, x in pin))

                out, depth = reconstruct(n, F, M, oracle)
                assert out == pop
                max_depth = max(max_depth, depth)
                runs += 1
    print(f"count queries: {runs} ternary populations, largest query {max_depth}")


def subsets(items, k):
    for size in range(k+1):
        for sub in combinations(items, size):
            yield frozenset(sub)


def components(n, edges, deleted):
    adj = [set() for _ in range(n)]
    for i, (x, y) in enumerate(edges):
        if i not in deleted:
            adj[x].add(y)
            adj[y].add(x)
    left = set(range(n))
    while left:
        comp = {left.pop()}
        todo = list(comp)
        while todo:
            x = todo.pop()
            fresh = adj[x] & left
            todo.extend(fresh)
            comp.update(fresh)
            left.difference_update(fresh)
        yield comp


def test_defect():
    # K5 permits direct verification through four signs. Its small cuts
    # are exactly the empty cut and the five stars.
    nodes = range(5)
    edges = list(combinations(nodes, 2))
    stars = [frozenset(i for i, e in enumerate(edges) if v in e) for v in nodes]
    tau = (-1, 1, 1, 1, 1)
    corrected = [[] for _ in nodes]
    for spin in product((-1, 1), repeat=len(edges)):
        defects = [v for v in nodes if prod(spin[i] for i in stars[v]) != tau[v]]
        assert defects
        if len(defects) == 1:
            corrected[defects[0]].append(spin)
    assert all(len(rows) == 64 for rows in corrected)
    tables, moment = {}, {}
    overlaps = alternatives = 0
    for side in subsets(range(10), 4):
        big = max(components(5, edges, side), key=len)
        assert len(big) >= 4
        view = sorted(side)
        for w in big:
            freq = Counter(tuple(x[i] for i in view) for x in corrected[w])
            if side in tables:
                assert tables[side] == freq
                alternatives += 1
            tables[side] = freq
        for j, i in enumerate(view):
            smaller = Counter()
            for word, mass in tables[side].items():
                smaller[word[:j]+word[j+1:]] += mass
            assert smaller == tables[side-{i}]
            overlaps += 1
        moment[side] = Q(sum(prod(x)*v for x, v in tables[side].items()), 64)
        expected = 1 if not side else tau[stars.index(side)] if side in stars else 0
        assert moment[side] == expected
    basis = list(subsets(range(10), 2))
    gram = [[moment[a ^ b] for a in basis] for b in basis]
    assert psd_rank(gram) == 41
    assert prod(moment[a] for a in stars) == -1
    print(f"K5: 5 defect locations with 64 solutions each, {len(tables)} tables")
    print(f"  {overlaps} deletions, {alternatives} alternative defects, "
          f"moment matrix {len(gram)} x {len(gram)}, PSD rank 41")


def interface():
    tables = [Counter(), Counter()]
    for w in product(F, repeat=4):
        split = sorted(Counter(w).values())
        if len(split) > 2:
            continue
        flag = int(split != [1, 3])
        copies = 1 if len(split) == 1 else 2
        for c, d in product(set(F)-set(w), repeat=2):
            tables[flag][w+(c, d)] += copies
    assert [sum(t.values()) for t in tables] == [48, 48]
    assert [sum(v for w, v in t.items() if w[4] != w[5]) for t in tables] == [0, 6]
    assert rank(tables[0]) == 5 and rank(tables[1]) == 6
    views = 0
    for view in subsets(range(6), 3):
        if not view or {4, 5} <= view:
            continue
        result = []
        for t in tables:
            h = Counter()
            for w, v in t.items():
                h[tuple(w[i] for i in sorted(view))] += v
            result.append(h)
        assert result[0] == result[1]
        views += 1
    assert views == 36
    print("four neighbors: 48 completions each, 36 matching views, gaps 0 and 1/8")


def linear_forms():
    # A bounded tuple may depend on many digits, and its forms may
    # satisfy exact linear dependencies. Compare all translates.
    for p in (2, 3, 5):
        n = 6
        forms = [tuple((int(i == j)+1) % p for i in range(n)) for j in range(3)]
        forms.extend([tuple((x+y) % p for x, y in zip(forms[0], forms[1])),
                      tuple((x-y) % p for x, y in zip(forms[1], forms[2]))])
        queries = list(combinations(range(5), 3))
        bad = set()
        for view in queries:
            for a in product(range(p), repeat=len(view)):
                v = tuple(sum(c*forms[i][j] for i, c in zip(view, a)) % p
                          for j in range(n))
                if any(v):
                    bad.add(v)
        h = 0
        while p**h <= len(bad):
            h += 1
        columns = []
        for j in range(n):
            skip = set()
            for v in bad:
                if v[j] and not any(v[j+1:]):
                    skip.add(tuple(-sum(v[k]*columns[k][i] for k in range(j))
                                   *pow(v[j], -1, p) % p for i in range(h)))
            columns.append(next(c for c in product(range(p), repeat=h) if c not in skip))

        def dot(x, y):
            return sum(a*b for a, b in zip(x, y)) % p

        space = {tuple(dot(c, u) for c in columns) for u in product(range(p), repeat=h)}
        all_words = set(product(range(p), repeat=n))
        unseen = all_words.copy()
        cells = 0

        def histogram(domain, view):
            return Counter(tuple(dot(w, forms[i]) for i in view) for w in domain)

        ref = [histogram(all_words, q) for q in queries]
        assert len(ref[queries.index((0, 1, 3))]) < p**3
        while unseen:
            x = min(unseen)
            coset = {tuple((a+b) % p for a, b in zip(x, y)) for y in space}
            assert coset <= unseen
            unseen.difference_update(coset)
            for view, expected in zip(queries, ref):
                tab = histogram(coset, view)
                assert tab.keys() == expected.keys()
                assert all(tab[w]*len(all_words) == expected[w]*len(coset) for w in tab)
            cells += 1
        print(f"linear forms over F{p}: {len(queries)} views, "
              f"{cells} cosets of {len(space)} distinct seeds")


def extend(n, d, pin, count):
    """Use only the count oracle, starting at an extendible rare pin."""
    pin = dict(pin)
    while True:
        m = count(tuple(pin.items()))
        chosen = dict(pin)
        for i in range(n):
            if i in pin:
                continue
            counts = [(count(tuple(pin.items())+((i, a),)), a) for a in F]
            best, letter = max(counts)
            if 2*best <= m:
                assert len(pin) < 2*d-2
                pin[i] = letter
                break
            chosen[i] = letter
        else:
            return tuple(chosen[i] for i in range(n))


def test_rare():
    n, d = 7, 4
    edges = [(i, (i+1) % n) for i in range(n)]
    rows = list(colorings(edges))
    assert len(rows) == 126

    def count(pin):
        return sum(all(w[i] == a for i, a in pin) for w in rows)

    successes = 0
    for s in range(3):
        for view in combinations(range(n), s):
            for pattern in product(F, repeat=s):
                pin = tuple(zip(view, pattern))
                if 0 < count(pin) < 2**(2*d-1-s):
                    w = extend(n, d, pin, count)
                    assert w in rows and all(w[i] == x for i, x in pin)
                    successes += 1
    print(f"rare pins on a seven-cycle: {successes} extensions")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    pair_deck()
    test_reading()
    test_rare()
    linear_forms()
    test_defect()
    interface()
    test_logic()
    test_selector()
    test_switch()
