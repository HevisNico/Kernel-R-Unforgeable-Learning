"""Checks for the fixed graph in Sections 6 and 7."""

from collections import Counter, defaultdict
from itertools import combinations, product


def words(length):
    return product(range(3), repeat=length)


def edges(d):
    for u in words(d):
        for j in range(d):
            for v in range(u[j] + 1, 3):
                yield u, u[:j] + (v,) + u[j + 1:]


def step_to_zero(x):
    j = next(i for i, v in enumerate(x) if v)
    return x[:j] + (0,) + x[j + 1:]


def make_tree(d, a):
    # Prefix length k, tail length t, one column per projective point.
    columns = [w for w in words(a) if any(w) and next(x for x in w if x) == 1]
    k = len(columns)
    t = d - k
    assert t >= 1 and 2*k + 1 == 3**a and a >= 2
    unit = {tuple(sign * x % 3 for x in col): (i, sign)
            for i, col in enumerate(columns) for sign in (1, 2)}
    assert len(unit) == 3**a - 1

    def decode(x):
        z = tuple(sum(a*b for a, b in zip(row, x)) % 3 for row in zip(*columns))
        if not any(z):
            return x
        i, sign = unit[z]
        return x[:i] + ((x[i] - sign) % 3,) + x[i+1:]

    owners = {x: decode(x) for x in words(k)}
    code = set(owners.values())
    assert len(code) == 3**(k-a)
    assert all(owners[c] == c for c in code)
    parent = {}
    zero = (0,) * t
    # A tree on the all-zero tail layer.
    for x in owners:
        if any(x):
            parent[x + zero] = step_to_zero(x) + zero
    for c in code:
        u, v = [((c[0]+i) % 3,) + c[1:] for i in (1, 2)]
        assert owners[u] == owners[v] == c
        for y in words(t):
            if y == zero:
                continue
            parent[u+y] = u + step_to_zero(y)
            parity = sum(b != 0 for b in u+y) % 2
            # All (c,y) have even depth.
            if parity == 1:
                parent[c+y], parent[v+y] = u+y, u+y
            else:
                parent[v+y], parent[c+y] = u+y, v+y
    leaves = set()
    for x, c in owners.items():
        for y in words(t):
            if y != zero and x+y not in parent:
                assert sum(a != b for a, b in zip(x, c)) == 1
                parent[x+y] = c+y
                leaves.add(x+y)
    return parent, leaves


def path(u, v, parent):
    def chain(x):
        nodes = [x]
        while x in parent:
            x = parent[x]
            nodes.append(x)
        return nodes
    a, b = chain(u), chain(v)
    while a and b and a[-1] == b[-1]:
        last = a.pop()
        b.pop()
    return a + [last] + b[::-1]


def bipartite(pairs):
    graph = defaultdict(list)
    for u, v in pairs:
        graph[u].append(v)
        graph[v].append(u)
    signs = {}
    for v in graph:
        if v in signs:
            continue
        signs[v] = 0
        stack = [v]
        while stack:
            x = stack.pop()
            for y in graph[x]:
                if y not in signs:
                    signs[y] = signs[x] ^ 1
                    stack.append(y)
                elif signs[x] == signs[y]:
                    return False
    return True


def check_tree():
    for d in (5, 8, 9):
        # Also test the short tail d=5 outside the asymptotic choice.
        a = 2
        k = (3**a-1)//2
        t = d-k
        m = d * 3**d
        parent, leaves = make_tree(d, a)
        root = (0,) * d
        assert len(parent) == 3**d-1 and root not in parent
        assert all(sum(a != b for a, b in zip(x, y)) == 1 for x, y in parent.items())
        assert not leaves.intersection(parent.values())
        for v in words(d):
            w, depth = v, 0
            while w in parent:
                w, depth = parent[w], depth + 1
                assert depth <= len(parent)
            assert w == root and (v not in leaves or depth % 2 == 1)
        data = [(x, y) for x, y in edges(d) if x in leaves and y in leaves]
        r = len(data)
        assert len(leaves) == (3**k - 3*3**(k-a)) * (3**t - 1)
        assert 2*r == (3**k - 3*3**(k-a)) * ((3**t-1)*(2*k-3)+2*t*(3**t-2))
        degree = Counter(x for edge in data for x in edge)
        assert all(degree[x] >= 2*d - 4 for x in leaves)
        tests = 0
        for i, e in enumerate(data):
            walk = path(*e, parent)
            assert len(walk) % 2 == 1 and not leaves.intersection(walk[1:-1])
            if d == 5 or i % 101 == 0:
                guards = list(zip(walk, walk[1:]))
                assert bipartite(guards) and not bipartite(guards+[e])
                sample = [data[(i + 17*j) % r] for j in range(1, 11)]
                for f in (data if d == 5 else sample):
                    if e == f:
                        continue
                    assert bipartite(guards+[f])
                    tests += 1
        print(f"d={d}: {r}/{m} data edges, {len(leaves)} designated leaves,"
              f" {tests} ordered projections tested")


def check_component_messages():
    # For every active bipartite data set on H2, compare all even-path
    # responses, normalized component colorings and rooted forest codes.
    n = 9
    ids = {x: j for j, x in enumerate(words(2))}
    pairs = [(ids[u], ids[v]) for u, v in edges(2)]
    order = list(combinations(range(n), 2))
    # Bit x of the following masks describes the binary labeling x.
    full = (1 << (1 << n)) - 1
    cuts = {(u, v): sum(1 << x for x in range(1 << n)
                        if (x >> u ^ x >> v) & 1) for u, v in order}

    def solutions(edges_on):
        possible = full
        for u, v in edges_on:
            possible &= cuts[min(u, v), max(u, v)]
        return possible

    by_queries, by_state, by_forest = {}, {}, {}
    accepted = 0
    tensor_checks = 0
    for mask in range(1 << len(pairs)):
        edges_on = [e for j, e in enumerate(pairs) if mask >> j & 1]
        valid = bipartite(edges_on)
        possible = solutions(edges_on)
        assert bool(possible) == valid
        assert possible.bit_count() ** 2 % 3 == int(valid)
        tensor_checks += 1
        if not valid:
            continue
        accepted += 1
        g = [[] for _ in range(n)]
        for u, v in edges_on:
            g[u].append(v)
            g[v].append(u)
        sign = [None] * n
        parent = list(range(n))
        for root in range(n):
            if sign[root] is not None:
                continue
            sign[root] = (root, 0)
            queue = [root]
            for u in queue:
                for v in g[u]:
                    if sign[v] is None:
                        parent[v] = u
                        sign[v] = (root, 1 - sign[u][1])
                        queue.append(v)
        forest = [(i, u) for i, u in enumerate(parent) if i != u]
        result = sum(1 << j for j, (u, v) in enumerate(order)
                     if sign[u][0] == sign[v][0] and sign[u][1] != sign[v][1])
        state = tuple(sign)
        assert by_state.setdefault(state, result) == result
        assert by_queries.setdefault(result, state) == state
        assert by_forest.setdefault(tuple(parent), state) == state
        assert solutions(forest) == possible
        forced = sum(1 << j for j, pair in enumerate(order)
                     if (possible & cuts[pair]) == possible)
        assert result == forced
    assert accepted == 83128 and len(by_state) == len(by_queries)
    # All rejected inputs have one extra state.
    total = 1 + len(by_queries)
    assert total == 17423
    print(f"H2 fixed graph: {tensor_checks} squared counts modulo three")
    print(f"H2 fixed graph: {accepted} accepted, {len(by_queries)} bipartite states plus failure,"
          f" {(total-1).bit_length()} bits needed")


def check_fixed():
    check_tree()
    check_component_messages()
