"""Run with python3 -B check.py. All examples are deterministic."""

from itertools import accumulate, combinations, product

from circuit import Cube, bit, bits, subsets, table
from slots import Schedule, pair


def adaptive(cube, f, transcripts):
    """Compare every two-read tree with the path-conflict certificate."""
    marked = f ^ cube.odd
    reach = [0] * len(cube.rows)
    for x in reversed(cube.rows):
        if bit(marked, x):
            reach[x] = 1 << x
            for i in bits(cube.top ^ x):
                reach[x] |= reach[x | (1 << i)]

    def feasible(x, a, y, b):
        forced = reach[0]
        excluded = marked & (1 << cube.top)
        for state, z in ((x, a), (y, b)):
            offset = 2 * (1 - z) + bit(f, state) - state.bit_count()
            if abs(offset) != bit(marked, state):
                return False
            if offset > 0:
                forced |= reach[state]
            if offset < 0:
                excluded |= 1 << state
        return not forced & excluded

    leaves = {(x, y): {(a, b) for a, b in product(range(2), repeat=2)
                       if feasible(x, a, y, b)}
              for x, y in product(cube.rows, repeat=2)}
    count = 0
    for root, left, right in product(cube.rows, repeat=3):
        actual = set()
        for z in transcripts:
            first = bit(z, root)
            actual.add((first, bit(z, right if first else left)))
        predicted = {(a, b) for a, b in leaves[root, left] if not a}
        predicted.update((a, b) for a, b in leaves[root, right] if a)
        assert actual == predicted
        count += 1
    return count


def three_inputs():
    cube = Cube(3)
    monotone = [f for f in range(256) if cube.drops(f) == 0]
    assert len(monotone) == 20
    # Any monotone output stage in (x,z) can be written P(x) OR (Q(x) AND z).
    observed = set()
    for p, q, h in product(monotone, repeat=3):
        z = cube.ones ^ h
        f = p | (q & z)
        observed.add((f, cube.extract(f, [z])))
    rebuilt = set()
    possible = trees = 0
    for f in range(256):
        good = f ^ cube.odd
        cuts = [u for u in subsets(good) if cube.valid(good, u)]
        assert bool(cuts) == (cube.drops(f) <= 1)
        possible += bool(cuts)
        transcripts = []
        for u in cuts:
            h, = cube.synthesize(f, u)
            transcripts.append(cube.ones ^ h)
            rebuilt.add((f, u))
        if cuts:
            trees += adaptive(cube, f, transcripts)
    assert rebuilt == observed
    print(f"n=3: 256 functions, {possible} feasible, 8000 one-NOT templates,"
          f" {len(rebuilt)} distinct (function, cut) pairs rebuilt")
    print(f"n=3: {trees} adaptive two-read trees, all canonical leaves match path conflicts")


def seven_inputs():
    cube = Cube(7)
    disjoint = splits = 0
    for a, b in product(range(16), repeat=2):
        def left(x, w):
            return bit(a, 2 * x + w)

        def right(x, w):
            return bit(b, 2 * x + w)

        A, B = [{x for x in range(2) if any(v(x, w) for w in range(2))}
                for v in (left, right)]
        plan = pair(3, 1, 1, left, right)
        f = table(x for x in cube.rows if plan.output(x))
        d = cube.drops(f)
        assert (d == 4 if A & B else 2 <= d <= 3)
        disjoint += not A & B
        for split in [set(bits(mask)) for mask in range(4)]:
            cut = table(x for x in cube.rows if plan.cut(x, [{0}, split, set()]))
            separates = A <= split and not split & B
            assert cube.valid(f ^ cube.odd, cut) == separates
            if separates:
                h, _ = cube.synthesize(f, cut)
                assert {x for x in range(2) if bit(h, plan.center(1, x))} == split
                splits += 1
    print(f"n=7: 256 verifier pairs, {disjoint} disjoint, {splits} separators"
          " recovered at the first NOT on the full cube")


def check_shapes(plan, labels):
    """Use actual cube neighbors to verify the compressed description."""
    layers = plan.shapes()
    passed = [{x for x in layer if plan.passes(t, x)} for t, layer in enumerate(layers)]
    cut = {x for layer in layers for x in layer if plan.cut(x, labels)}
    assert 0 in cut and plan.top not in cut
    forward = {0}
    backward = {plan.top}
    off = 0
    for t, layer in enumerate(layers):
        for x in layer:
            assert x.bit_count() == plan.prefix(x) == t
            assert (plan.output(x) == (t % 2 == 0)) == (x in passed[t])
        if t == plan.n:
            break
        for x in passed[t]:
            for i in bits(plan.top ^ x):
                y = x | (1 << i)
                if y not in layers[t + 1]:
                    # The next required slot is still empty on every such edge.
                    assert plan.output(y) == (t % 2 == 0)
                    off += 1
                elif y in passed[t + 1]:
                    assert x not in cut or y in cut
                    if x in forward:
                        forward.add(y)
    for t in reversed(range(1, plan.n + 1)):
        for y in passed[t] & backward:
            backward.update(x for i in bits(y) if (x := y ^ (1 << i)) in passed[t - 1])
    assert forward <= cut and not backward & cut
    return forward, backward, sum(map(len, layers)), off


def lift_three_inputs():
    """Lift every marked 3-cube to three links and two 2-bit labels."""
    cube = Cube(3)
    # Label 3 is unused in each interior layer. The endpoints have empty labels.
    layers = [[0], [1, 2, 4], [3, 5, 6], [7]]
    paths = cuts = 0
    for f in range(256):
        marked = f ^ cube.odd

        def edge(i):
            def verify(a, b, _):
                if a >= len(layers[i]) or b >= len(layers[i + 1]):
                    return False
                x, y = layers[i][a], layers[i + 1][b]
                return (x & y) == x and bit(marked, x) and bit(marked, y)
            return verify

        plan = Schedule(4, [0, 2, 2, 0], [(1, edge(i)) for i in range(3)])
        reached = {0}
        for t, layer in enumerate(plan.shapes()[1:], start=1):
            reached = {x for x in layer if plan.output(x) == (t % 2 == 0)
                       and any((x ^ (1 << j)) in reached for j in bits(x))}
        assert (plan.top in reached) == (cube.drops(f) == 2)
        paths += plan.top in reached

        for u in subsets(marked):
            if not cube.valid(marked, u):
                continue
            labels = [{j for j, x in enumerate(layer) if bit(u, x)} for layer in layers]
            labels[0] = {0}
            check_shapes(plan, labels)
            restored = table(x for i, layer in enumerate(layers) for j, x in enumerate(layer)
                             if bit(marked, x) and plan.cut(plan.center(i, j), labels))
            assert restored == u
            cuts += 1
    print(f"n=3 to n=15: all 256 functions lifted, {paths} full paths,"
          f" {cuts} cuts recovered at the centers")


def two_centers():
    # A and B have two possible labels each. E links their two layers.
    no_path = independent = consistent = partial = conflicts = 0
    free_pairs = implications = 0
    choices = [set(bits(mask)) for mask in range(4)]
    for a, e, b in product(choices, range(16), choices):
        edges = {(x, y) for x, y in product(range(2), repeat=2) if bit(e, 2 * x + y)}
        if any(x in a and y in b for x, y in edges):
            continue
        no_path += 1
        to_end = {x for x, y in edges if y in b}
        from_start = {y for x, y in edges if x in a}
        plan = Schedule(4, [0, 1, 1, 0],
                        [(1, lambda _, x, w: x in a),
                         (1, lambda x, y, w: (x, y) in edges),
                         (1, lambda y, _, w: y in b)])
        extensions = []
        for u, v in product(choices, repeat=2):
            if not (a <= u and not u & to_end and from_start <= v and not v & b):
                continue
            independent += 1
            labels = [{0}, u, v, set()]
            if any(x in u and y not in v for x, y in edges):
                continue
            consistent += 1
            extensions.append((u, v))
            past, future, _, _ = check_shapes(plan, labels)
            for i, forced_in, forced_out in [(1, a, to_end), (2, from_start, b)]:
                assert {x for x in range(2) if plan.center(i, x) in past} == forced_in
                assert {x for x in range(2) if plan.center(i, x) in future} == forced_out
        # Two unfixed labels can be linked in one direction, never both.
        columns = [tuple(x in uv[i] for uv in extensions)
                   for i, x in product(range(2), repeat=2)]
        free = [column for column in columns if len(set(column)) == 2]
        for first, second in combinations(free, 2):
            patterns = set(zip(first, second))
            assert first != second and len(patterns) in (3, 4)
            free_pairs += 1
            implications += len(patterns) == 3
        # A partial transcript fixes any subset of the four internal labels.
        for answers in product([None, 0, 1], repeat=4):
            partial += 1
            p, q = ({j for j in range(2) if answers[i + j] == 1} for i in [0, 2])
            r, s = ({j for j in range(2) if answers[i + j] == 0} for i in [0, 2])
            extendible = any(p <= u and not r & u and q <= v and not s & v
                             for u, v in extensions)
            conflict = bool((p | a) & r or q & (s | b)
                            or any(x in (p | a) and y in (s | b) for x, y in edges))
            assert extendible != conflict
            conflicts += conflict
    assert independent > consistent
    print(f"n=15: {no_path} of 256 layered graphs have no path,"
          f" {independent} independent choices, {consistent} extend,"
          f" {independent - consistent} fail closure")
    print(f"n=15: {partial} partial transcripts, {conflicts} path conflicts,"
          f" {partial - conflicts} extend")
    print(f"n=15: {free_pairs} pairs of free labels, {implications} one-way implications,"
          " 0 forced equalities")


def incompatible_choices():
    plan = Schedule(4, [0, 1, 1, 0],
                    [(1, lambda _, x, w: x == 0),
                     (1, lambda x, y, w: x == y == 1),
                     (1, lambda y, _, w: y == 0)])
    cube = Cube(15)
    f = table(x for x in cube.rows if plan.output(x))
    assert cube.drops(f).bit_length() == 3
    for u, v in product([0, 1], repeat=2):
        labels = [{0}, {0, 1} if u else {0}, {1} if v else set(), set()]
        cut = table(x for x in cube.rows if plan.cut(x, labels))
        assert cube.valid(f ^ cube.odd, cut) == (u <= v)
    print("n=15: all 32768 inputs checked for the link 1 -> 1, 3 of 4 choices extend")


def graph_example():
    edges = list(combinations(range(4), 2))

    def verify(g, word):
        c = [(word >> (2 * i)) & 3 for i in range(4)]
        return 3 not in c and all(not bit(g, j) or c[u] != c[v]
                                  for j, (u, v) in enumerate(edges))

    def left(g, a):
        return g.bit_count() % 2 == 0 and verify(g, a)

    def right(g, b):
        return g.bit_count() % 2 == 1 and verify(g, b)

    plan = pair(6, len(edges), 8, left, right)
    graphs = range(1 << len(edges))
    split = {g for g in graphs if g.bit_count() % 2 == 0}
    past, future, count, off = check_shapes(plan, [{0}, split, set()])
    A = {g for g in graphs if plan.center(1, g) in past}
    B = {g for g in graphs if plan.center(1, g) in future}
    # Independent reference, with three colors and no invalid two-bit codes.
    possible = {g for g in graphs if any(all(c[edges[j][0]] != c[edges[j][1]]
                                            for j in bits(g))
                                        for c in product(range(3), repeat=4))}
    assert A == possible & split and B == possible - split
    assert split - A == {63}  # K4 is admitted by the cut but has no history.
    print(f"n=63: {count} ordered states, {off} exits to unordered states checked")
    print(f"4 vertices: {len(A)} past, {len(B)} future, {len(split)} in the cut,"
          " K4 in the cut with neither path")


def raw_edges():
    """Compare the dual-rail gate with an ordinary circuit on raw edges."""
    for v in range(4, 7):
        edges = list(combinations(range(v), 2))
        q = len(edges)
        # Enumerate subgraphs of each complete tripartite graph.
        possible = set()
        for colors in product(range(3), repeat=v - 1):
            c = (0,) + colors
            cross = table(i for i, (a, b) in enumerate(edges) if c[a] != c[b])
            possible.update(subsets(cross))
        limit = v * v // 3
        assert max(g.bit_count() for g in possible) == limit
        base = max(possible, key=int.bit_count)
        chain = list(accumulate((1 << i for i in bits(base)), int.__or__, initial=0))
        assert set(chain) <= possible
        forced = sum(g.bit_count() % 2 for g in chain)
        assert forced == (limit + 1) // 2

        # The clipped separator attains the forced number of drops.
        d = [0] * (1 << q)
        for g in range(1 << q):
            w = g.bit_count()
            label = min(w, limit) % 2 == 0
            if g in possible:
                assert label == (w % 2 == 0)
            if g:
                drop = not label and w <= limit
                d[g] = max(d[g ^ (1 << i)] for i in bits(g)) + drop
        assert d[-1] == forced
        # Both physical rails for every edge are essential, already at weights 0,1,2.
        assert all(g in possible for g in range(1 << q) if g.bit_count() <= 2)
        print(f"v={v}: {len(possible)} colorable, {q} raw edges, {forced} forced drops,"
              f" {forced.bit_length()} NOT gates necessary and sufficient on raw edges")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    three_inputs()
    seven_inputs()
    lift_three_inputs()
    two_centers()
    incompatible_choices()
    graph_example()
    raw_edges()
