"""Finite checks for How many cycles can a local tour hide?

Python 3.10+ and the standard library. The small repeated-row graph does
not satisfy the expansion hypothesis. No random instances are used.
"""

from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial
from typing import NamedTuple


if not __debug__:
    raise SystemExit("Run without -O so that all checks are enabled.")


def triples(q, rhs):
    def allowed(t):
        diff = sum(t) - rhs
        return diff % 2 == 0 or (q == 6 and diff % 3 == 0)

    return tuple(t for t in product(range(q), repeat=3) if allowed(t))


def circuit(items):
    return zip(items, items[1:] + items[:1])


def local_checks(q):
    values = range(q)
    legal = [set(triples(q, b)) for b in values]
    size = 4 if q == 2 else 240
    shifts = blocks = 0
    for b in values:
        for delta in product(values, repeat=3):
            target = legal[(b + sum(delta)) % q]
            moved = {tuple((x + y) % q for x, y in zip(t, delta)) for t in legal[b]}
            assert moved == target
            shifts += 1
        for i, t in product(range(3), values):
            leaves = sorted(a for a in legal[b] if a[i] != t)
            route = [pair for a in leaves for pair in ((None, a), (a, None))]
            assert len(route) == len(set(route)) == size
            assert all(x[1] == y[0] for x, y in circuit(route))
            assert {x[0] for x in route} == {None, *leaves}
            blocks += 1
    for x, a in product(values, repeat=2):
        visits = [x] + [(a + j) % q for j in range(1, q)]
        assert q - len(set(visits)) == int(x != a)
        if x != a:
            assert visits.count(x) == 2 and a not in visits
    print(f"{q} values. {blocks} blocks, {shifts} shifts, {q*q} coordinate pairs.")


class Example(NamedTuple):
    vertices: list
    edges: set
    owner: dict
    blocks: dict
    stages: list
    marks: dict


def example(rhs, repeat):
    # Three variable threads, then two row threads on the same variables.
    stages = [[] for _ in range(5)]
    vertices = list(range(5))
    blocks, marks, owner = {}, {}, {}
    edges = set()
    for j, i, step in product(range(2), range(3), range(repeat)):
        stage = (j, i, step)
        stages[i].append(stage)
        stages[3 + j].append(stage)
        for t in (0, 1):
            block = blocks[stage, t] = []
            center = (i, t)
            for a in triples(2, rhs[j]):
                if a[i] == t:
                    continue
                leaf = (3 + j, a)
                for pair in ((center, leaf), (leaf, center)):
                    v = len(vertices)
                    vertices.append(v)
                    marks[v] = pair
                    block.append(v)
            edges.update((u, v) for u, v in product(block, repeat=2)
                         if marks[u][1] == marks[v][0])

    for thread, order in enumerate(stages):
        def ports(stage, side):
            return [v for bit in (0, 1) for v in blocks[stage, bit]
                    if marks[v][side][0] == thread]

        edges.update((thread, u) for u in ports(order[0], 0))
        edges.update((v, (thread + 1) % 5) for v in ports(order[-1], 1))
        for first, second in zip(order, order[1:]):
            for u, v in product(ports(first, 1), ports(second, 0)):
                if marks[u][1] == marks[v][0]:
                    edges.add((u, v))
    for u, v in edges:
        assert u != v
        owner[u, v] = marks[u][1][0] if u >= 5 else u
        assert owner[u, v] == (marks[v][0][0] if v >= 5 else (v - 1) % 5)
    assert len(vertices) == 5 + 48 * repeat
    assert all(max(Counter(e[j] for e in edges).values()) <= 4 for j in (0, 1))
    return Example(vertices, edges, owner, blocks, stages, marks)


def cycle_count(vertices, edges):
    to = dict(edges)
    assert len(edges) == len(vertices)
    assert sorted(to) == sorted(to.values()) == vertices
    unseen = set(vertices)
    count = 0
    while unseen:
        u = next(iter(unseen))
        count += 1
        while u in unseen:
            unseen.remove(u)
            u = to[u]
    return count


def positive_tour(g):
    route = []
    for thread, order in enumerate(g.stages):
        route.append(thread)
        for stage in order:
            bit = int(thread >= 3)
            mark = (thread, (0, 0, 0) if bit else 0)
            path = next(p for p in permutations(g.blocks[stage, bit])
                        if g.marks[p[0]][0] == mark == g.marks[p[-1]][1]
                        and all(e in g.edges for e in zip(p, p[1:])))
            route.extend(path)
    assert sorted(route) == g.vertices
    assert all(e in g.edges for e in circuit(route))
    return route


def repeated_checks():
    for repeat in (1, 2, 4, 8):
        positive_tour(example((0, 0), repeat))
        g = example((0, 1), repeat)
        empty_counts = Counter()
        for state in product((0, 1), (0, 1), (0, 1), triples(2, 0), triples(2, 1)):
            # One explicit cover for each choice of states of the five threads.
            chosen = set()
            for t, order in enumerate(g.stages):
                last = t
                for stage in order:
                    bit = state[t] if t < 3 else 1 - state[t][stage[1]]
                    block = g.blocks[stage, bit]
                    head = next(v for v in block if g.marks[v][0] == (t, state[t]))
                    chosen.add((last, head))
                    last = next(v for v in block if g.marks[v][1] == (t, state[t]))
                chosen.add((last, (t + 1) % 5))
            free_tails = set(g.vertices) - {u for u, _ in chosen}
            free_heads = set(g.vertices) - {v for _, v in chosen}
            empty = 0
            for block in g.blocks.values():
                empty += set(block) <= free_heads
                for mark in {g.marks[v][0] for v in block}:
                    left = [v for v in block if v in free_tails and g.marks[v][1] == mark]
                    right = [v for v in block if v in free_heads and g.marks[v][0] == mark]
                    assert len(left) == len(right)
                    chosen.update(zip(left, right))
            assert chosen <= g.edges
            assert cycle_count(g.vertices, chosen) >= empty >= repeat
            empty_counts[empty] += 1
        assert sum(empty_counts.values()) == 128 and min(empty_counts) == repeat
        stages = "stage" if repeat == 1 else "stages"
        print(f"{repeat} {stages}. Tour on {len(g.vertices)} vertices, 128 covers on the other graph, "
              f"minimum empty blocks {min(empty_counts)}.")


def factors(g):
    """Enumerate matchings separately on the five bipartite factors."""
    result = []
    for thread, order in enumerate(g.stages):
        adj = defaultdict(list)
        for u, v in sorted(g.edges):
            if g.owner[u, v] == thread:
                adj[u].append(v)
        tails = sorted(adj, key=lambda u: len(adj[u]))
        assert len(tails) == len({v for values in adj.values() for v in values})
        found = []

        def search(i, used, chosen):
            if i == len(tails):
                states = []
                for stage in order:
                    block = set(g.blocks[stage, 0] + g.blocks[stage, 1])
                    entries = [g.marks[v][0] for u, v in chosen if v in block and u not in block]
                    assert len(entries) == 1
                    states.append(entries[0])
                assert len(set(states)) == 1 and states[0][0] == thread
                found.append(frozenset(chosen))
                return
            u = tails[i]
            for v in adj[u]:
                if v not in used:
                    search(i + 1, used | {v}, chosen + [(u, v)])

        search(0, set(), [])
        result.append(found)
    return result


def accepted(vertices, choices):
    """Test reachability in the union of covers, also after one vertex loss."""
    if not all(choices):
        return False
    union = set().union(*(matching for group in choices for matching in group))
    rows = [1 << u for u in vertices]
    for u, v in union:
        rows[u] |= 1 << v
    for deleted in [None] + vertices:
        mask = (1 << len(vertices)) - 1
        if deleted is not None:
            mask ^= 1 << deleted
        reach = [r & mask for r in rows]
        for k in vertices:
            if k != deleted:
                for i in vertices:
                    if (reach[i] >> k) & 1:
                        reach[i] |= reach[k]
        if deleted is None:
            if not all(row == mask for row in reach):
                return False
        else:
            for i in vertices:
                if i == deleted:
                    continue
                missing = mask & ~reach[i]
                while missing:
                    low = missing & -missing
                    if not (reach[low.bit_length() - 1] >> i) & 1:
                        return False
                    missing ^= low
    return True


def minimal_example():
    g = example((0, 1), 1)
    choices = factors(g)
    assert accepted(g.vertices, choices)
    assert list(map(len, choices)) == [128, 128, 128, 4, 4]

    def without(edge):
        index = g.owner[edge]
        smaller = choices.copy()
        smaller[index] = [matching for matching in choices[index] if edge not in matching]
        return smaller

    remaining = g.edges.copy()
    for edge in sorted(g.edges):
        reduced = without(edge)
        if accepted(g.vertices, reduced):
            remaining.remove(edge)
            choices = reduced
    assert accepted(g.vertices, choices)
    assert all(not accepted(g.vertices, without(edge)) for edge in remaining)
    assert remaining == set().union(*(m for group in choices for m in group))
    histogram = Counter(cycle_count(g.vertices, set().union(*parts))
                        for parts in product(*choices))
    assert len(g.edges) == 152 and len(remaining) == 60 and histogram == {3: 2}
    print("53 vertices. 152 arcs before deletion, 60 at the end, 2 covers of 3 cycles.")
    print("All 60 further single-arc deletions fail the reachability test.")


def device(port_count):
    """Balanced test trees. Each internal node may swap its children."""
    arcs = set()
    leaves = {}

    def tree(lo, hi):
        if hi == lo + 1:
            v = (lo, hi, "leaf")
            leaves[lo] = v
            return v, v, lambda _: [v]
        mid = (lo + hi) // 2
        left, right = tree(lo, mid), tree(mid, hi)
        start, ret, split, end = [(lo, hi, label) for label in "URDZ"]
        arcs.update(((start, ret), (ret, start), (ret, split), (start, split)))
        for first, last in ((left, right), (right, left)):
            arcs.update(((split, first[0]), (first[1], ret),
                         (first[1], last[0]), (first[1], end)))

        def walk(i):
            if i is None:
                return [start, ret, split] + left[2](None) + right[2](None) + [end]
            first, last = (left, right) if i < mid else (right, left)
            return first[2](i) + [ret, start, split] + last[2](None) + [end]

        return start, end, walk

    root, end, walk = tree(0, port_count)
    nodes = {v for e in arcs for v in e} | {root}
    assert len(nodes) == 5 * port_count - 4
    incoming = Counter(v for u, v in arcs)
    outgoing = Counter(u for u, v in arcs)
    for v in leaves.values():
        incoming[v] += 1
    outgoing[end] += 1
    assert max(incoming.values()) <= 3 and max(outgoing.values()) <= 3
    assert 2 * len(nodes) <= (40 if port_count <= 4 else 7200)
    for i in range(port_count):
        path = walk(i)
        assert len(path) == len(nodes) and set(path) == nodes
        assert path[0] == leaves[i] and path[-1] == end
        assert all(e in arcs for e in zip(path, path[1:]))
    return port_count


def transcript(parts):
    """Exact counts for two adaptive queries on uniformly labelled cycles.

    The first query uses label zero. Based on its answer, the second either
    selects a neighbour or chooses a fresh label. Count all completions of
    the partially exposed labelling by a factorial.
    """
    n = sum(parts)
    pred, succ = {}, {}
    first = 0
    for length in parts:
        for i in range(length):
            succ[first + i] = first + (i + 1) % length
            pred[succ[first + i]] = first + i
        first += length

    counts = Counter()

    def visit(labels, target, history):
        unlabelled = set(range(n)) - labels.keys()
        roots = [v for v, value in labels.items() if value == target] or unlabelled
        for u in roots:
            known = {**labels, u: target}
            fresh = [v for v in (pred[u], succ[u]) if v not in known]
            unused = set(range(n)) - set(known.values())
            for values in permutations(unused, len(fresh)):
                mapping = {**known, **dict(zip(fresh, values))}
                left, right = mapping[pred[u]], mapping[succ[u]]
                row = history + ((target, left, right),)
                if history:
                    counts[row] += factorial(n - len(mapping))
                else:
                    other = min(unused - set(values))
                    visit(mapping, left if left < right else other, row)

    visit({}, 0, ())
    assert sum(counts.values()) == factorial(n)
    return counts


def flow_check():
    """Pointwise four-position flow identity and all oriented cuts on five vertices."""
    vertices = list(range(5))
    checks = 0
    for route in permutations(vertices):
        edges = set(circuit(route))
        for a, b in permutations(vertices, 2):
            interval = {(route.index(a) + j) % 5
                        for j in range((route.index(b) - route.index(a)) % 5)}
            flow = {(i, j) for i, j in edges if route.index(i) in interval}
            for v in vertices:
                net = sum((u == v) - (w == v) for u, w in flow)
                assert net == (v == a) - (v == b)
            for sides in product((False, True), repeat=3):
                inside = {b} | {v for v, bit in zip(sorted(set(vertices) - {a, b}), sides)
                                if bit}
                enters = {(u, v) for u, v in edges if u not in inside and v in inside}
                leaves = {(u, v) for u, v in edges if u in inside and v not in inside}
                assert len(enters) - 1 == len(enters - flow) + len(leaves & flow)
                checks += 1
    # In a binary row, test every odd subset of legal tuples as signed
    # weights reduced modulo two, not just point masses.
    for rhs in (0, 1):
        for bits in product(range(2), repeat=4):
            if sum(bits) % 2:
                weights = list(zip(triples(2, rhs), bits))
                coord = [(1 - sum(w for a, w in weights if not a[i])) % 2
                         for i in range(3)]
                assert sum(coord) % 2 == rhs
    print(f"{checks} directed cut identities and 16 binary weight vectors.")


def six_position_check():
    """Construct the old word for each one-row atom, before the port trees."""
    runs = 0
    for rhs in range(6):
        legal = triples(6, rhs)
        routes = {}
        for i, t in product(range(3), range(6)):
            # An old vertex is (coordinate, block, leaf tuple, direction).
            routes[i, t] = tuple((i, t, a, direction) for a in legal if a[i] != t
                                 for direction in (0, 1))
        universe = set(range(4)).union(*routes.values())
        assert len(universe) == 4324
        for p in (2, 3):
            for state in legal:
                if sum(state) % p != rhs % p or any(x % (6 // p) for x in state):
                    continue
                route = []
                for i in range(3):
                    route.append(i)
                    route.extend(routes[i, state[i]])
                route.append(3)
                for i in range(3):
                    for step in range(1, 6):
                        t = (state[i] + step) % 6
                        block = routes[i, t]
                        j = block.index((i, t, state, 1))
                        route.extend(block[j:] + block[:j])
                assert len(route) == len(universe) and set(route) == universe

                def mark(v, output):
                    i, t, a, direction = v
                    return (i, t) if direction == output else (3, a)

                for u, v in circuit(route):
                    if isinstance(u, int):
                        assert mark(v, 0)[0] == u
                    elif isinstance(v, int):
                        assert (mark(u, 1)[0] + 1) % 4 == v
                    else:
                        assert mark(u, 1) == mark(v, 0)
                        if u[:2] != v[:2]:
                            # Only the row thread crosses blocks in this example.
                            i, t = u[:2]
                            assert mark(u, 1) == (3, state)
                            if (t - state[i]) % 6 == 5:
                                assert v[:2] == (i + 1, (state[i + 1] + 1) % 6)
                            else:
                                assert v[:2] == (i, (t + 1) % 6)
                runs += 1
    assert runs == 78
    print(f"Six values. {runs} full one-row tours on 4,324 vertices.")




def signed_check():
    """Push both laws for one six-value row through several projections."""
    checks = 0
    for rhs in range(6):
        signed = Counter()
        positive = Counter()
        for p, coefficient in ((2, -2), (3, 1)):
            law = [t for t in triples(6, rhs)
                   if (sum(t) - rhs) % p == 0 and all(x % (6 // p) == 0 for x in t)]
            assert len(law) == p**2
            for t in law:
                positive[t] += 36 // len(law)
                signed[t] += coefficient
        assert sum(positive.values()) == 72 and sum(signed.values()) == 1
        for mask in range(8):
            projected = Counter()
            support = set()
            for t in positive:
                key = tuple(v for i, v in enumerate(t) if mask & (1 << i))
                support.add(key)
                projected[key] += signed[t]
            assert sum(projected.values()) == 1 and set(projected) <= support
            checks += 1
    print(f"{checks} projections of the two one-row laws, signed mass one.")


def separator_check():
    """Splice component placements sharing a separator and first gap occupants."""
    # S = {0, 1, 2}. The other components are {3, 4, 5} and {6, 7}.
    vertices = tuple(range(8))
    groups = defaultdict(lambda: (set(), set()))
    for suffix in permutations(vertices[1:]):
        order = (0,) + suffix
        if any(u >= 3 and v >= 3 and (u < 6) != (v < 6) for u, v in circuit(order)):
            continue
        key = tuple((order.index(i), order[(order.index(i) + 1) % 8]) for i in range(3))
        left, right = groups[key]
        left.add(tuple(order.index(i) for i in range(3, 6)))
        right.add(tuple(order.index(i) for i in range(6, 8)))
    joins = 0
    for key, (left, right) in groups.items():
        fixed = tuple(i for i, _ in key)
        for a, b in product(left, right):
            placement = fixed + a + b
            assert tuple(sorted(placement)) == vertices
            assert all(placement[v] == (i + 1) % 8 for i, v in key)
            joins += 1
    assert joins and any(len(a) > 1 for a, _ in groups.values())
    print(f"{len(groups)} separator records, {joins} compatible joins.")


def tree_check():
    """Two correlated tours give four after independent conditioning on two branches."""
    n = 14
    first = tuple(range(n))
    second = (0, 1, 3, 2, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13)
    tours = (first, second)
    bags = [(0, 7)]
    parents = [-1]
    for base in (0, 7):
        a, b, c, d, e, f = range(base + 1, base + 7)
        parents.extend((0, len(bags), len(bags) + 1))
        bags.extend(((0, 7, a, b, c, d), (0, 7, d, e), (0, 7, e, f)))
    edges = set().union(*(set(circuit(t)) for t in tours))
    assert all(any({u, v} <= set(bag) for bag in bags) for u, v in edges)
    assert 2 * max(map(len, bags)) < n
    for v in range(n):
        containing = {i for i, bag in enumerate(bags) if v in bag}
        assert sum(parents[i] not in containing for i in containing) == 1

    def records(t, bag):
        return tuple((v, t.index(v), t[(t.index(v) + 1) % n]) for v in bag)

    for bag in bags:
        law = Counter(records(t, bag) for t in tours)
        for record, weight in law.items():
            demands = [(v, a) for v, a, _ in record]
            demands.extend((j, (a + 1) % n) for _, a, j in record)
            assert weight == sum(all(t[a] == v for v, a in demands) for t in tours)
        for v in bag:
            reduced = tuple(u for u in bag if u != v)
            marginal = Counter()
            for record, weight in law.items():
                marginal[tuple(item for item in record if item[0] != v)] += weight
            assert marginal == Counter(records(t, reduced) for t in tours)

    # The root records are constant. The remaining records in either branch
    # are determined after choosing that branch's first non-root bag.
    assert records(first, bags[0]) == records(second, bags[0])
    glued = []
    for left, right in product(tours, repeat=2):
        joined = left[:7] + right[7:]
        assert sorted(joined) == list(first)
        assert set(circuit(joined)) <= edges
        for i, bag in enumerate(bags):
            assert records(joined, bag) == records(left if i < 4 else right, bag)
        glued.append(joined)
    assert len(set(glued)) == 4
    before = Counter(e for t in tours for e in circuit(t))
    after = Counter(e for t in glued for e in circuit(t))
    assert after == before + before
    print("Seven bags on 14 vertices. Two tours recombine into four with identical arc marginals.")




def main():
    for q in (2, 6):
        local_checks(q)
    repeated_checks()
    minimal_example()
    lengths = (1, 2, 3, 4, 6, 120, 121, 144, 240, 720)
    paths = sum(device(q) for q in lengths)
    print(f"{len(lengths)} binary port trees, {paths} full routes.")
    counts = transcript((10,))
    assert counts == transcript((5, 5))
    # Reading an adjacent vertex reveals a return path in a directed triangle.
    assert transcript((6,)) != transcript((3, 3))
    print(f"Two reads. {sum(counts.values())} labellings per graph, {len(counts)} transcripts.")
    flow_check()
    six_position_check()
    signed_check()
    separator_check()
    tree_check()


if __name__ == "__main__":
    main()
