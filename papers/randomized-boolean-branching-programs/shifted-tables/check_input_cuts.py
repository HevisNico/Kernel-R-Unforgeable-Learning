"""Finite checks for Counting inputs across a circuit cut. Python 3.10+.

Inputs are 0,...,n-1. Subsequent vertices are listed in topological order.
A binary gate (u, v, table) returns bit x_u + 2*x_v of table. In pass
examples a negative predecessor -j-1 denotes bit j of the public value.
These exact small checks make no claim about asymptotic constants.
"""

from collections import Counter, deque
from itertools import combinations, product


def wires(n, gates):
    return [(u, n+j) for j, (a, b, _) in enumerate(gates)
            for u in (a, b) if u >= 0]


def evaluate(n, gates, word, z=0):
    vals = [(word >> i) & 1 for i in range(n)]

    def get(u):
        return vals[u] if u >= 0 else (z >> (-1-u)) & 1

    for a, b, table in gates:
        vals.append((table >> (get(a) + 2*get(b))) & 1)
    return vals[-1]


def search(n, gates, parts, h, width=1, step=lambda j, state, x: 0):
    """Theorems on pp. 2-4. Return a witness, possibly None, and coverage.

    Inputs outside the supplied parts are fixed to zero. A private string
    is stored as a word in the original bit positions. The optional pass
    starts in state zero and reads the private strings in part order.
    """
    size = n + len(gates)
    fixed = len(parts)
    owner = [fixed]*size
    for j, part in enumerate(parts):
        for u in part:
            assert owner[u] == fixed
            owner[u] = j
    groups = [[] for _ in range(fixed+1)]
    for u, j in enumerate(owner):
        groups[j].append(u)
    initial = []
    for group in groups[:-1]:
        ids = [u for u in group if u < n]
        initial.append([sum(bit << u for bit, u in zip(x, ids))
                        for x in product((0, 1), repeat=len(ids))])
    initial.append([0])
    t = sum(j != fixed for j in owner[:n])
    outgoing = Counter(u for u, v in wires(n, gates) if owner[u] != owner[v])
    b = sum(cost for u, cost in outgoing.items() if owner[u] != fixed)
    if t <= h:
        raise ValueError("This slice cannot certify coverage")
    levels = max(0, h+1-(t-b))
    assert 0 <= levels <= b

    def count(lists, z):
        if not lists[fixed]:
            return 0, None
        dp = {0: (1, 0)}
        for j in range(fixed):
            new = {}
            for state, (weight, sample) in dp.items():
                for x in lists[j]:
                    after = step(j, state, x)
                    assert 0 <= after < width
                    new[after] = (new.get(after, (0, None))[0]+weight, sample | x)
            dp = new
        return dp.get(z, (0, None))

    def local(target, x, z, transcript):
        values = transcript.copy()

        def value(u):
            return values[u] if u >= 0 else (z >> (-1-u)) & 1

        for u in groups[owner[target]]:
            if u < n:
                values[u] = (x >> u) & 1
            else:
                a, b, table = gates[u-n]
                values[u] = (table >> (value(a) + 2*value(b))) & 1
            if u == target:
                return values[u]
        raise AssertionError("Missing target")

    def split(u, lists, z, transcript):
        j = owner[u]
        buckets = [[], []]
        for x in lists[j]:
            buckets[local(u, x, z, transcript)].append(x)
        options = []
        for bit, bucket in enumerate(buckets):
            next_lists = lists.copy()
            next_lists[j] = bucket
            total, word = count(next_lists, z)
            if total:
                options.append((total, bit, word, next_lists))
        return options

    total = 0
    hit = None
    for z in range(width):
        if not count(initial, z)[0]:
            continue
        paths = [(initial, {})]
        used = 0
        for u in sorted(outgoing):
            extend = []
            for lists, transcript in paths:
                opts = split(u, lists, z, transcript)
                # Repeated wires carry an identical public value.
                if owner[u] == fixed or used >= levels:
                    opts = [max(opts, key=lambda a: a[0])]
                for _, bit, _, next_lists in opts:
                    extend.append((next_lists, {**transcript, u: bit}))
            if owner[u] != fixed:
                used += outgoing[u]
            paths = extend
        assert used == b
        for lists, transcript in paths:
            total += count(lists, z)[0]
            for _, bit, word, _ in split(size-1, lists, z, transcript):
                if bit:
                    assert evaluate(n, gates, word, z)
                    hit = word
    assert (1 << (t-b+levels)) <= total <= (1 << t)
    return hit, total


def cut_stats(edges, inputs, A):
    return (len(inputs & A),
            sum(u in A and v not in A for u, v in edges),
            sum(u not in A and v in A for u, v in edges))


def largest_min_cut(vertices, arcs, forced, sink):
    """Augment unit paths, then exclude all vertices still reaching sink."""
    residual = Counter(arcs)
    value = 0
    while True:
        prev = {v: None for v in forced}
        queue = deque(sorted(forced))
        while queue and sink not in prev:
            u = queue.popleft()
            for v in vertices:
                if v not in prev and residual[u, v] > 0:
                    prev[v] = u
                    queue.append(v)
        if sink not in prev:
            break
        v = sink
        while prev[v] is not None:
            u = prev[v]
            residual[u, v] -= 1
            residual[v, u] += 1
            v = u
        value += 1
    reach = {sink}
    queue = deque([sink])
    while queue:
        v = queue.popleft()
        for u in vertices:
            if u not in reach and residual[u, v] > 0:
                reach.add(u)
                queue.append(u)
    R = set(vertices) - reach
    assert forced <= R and sink not in R
    assert sum(u in R and v not in R for u, v in arcs) == value
    return value, R


def useful(edges, inputs, A, q):
    t, out, inc = cut_stats(edges, inputs, A)
    return t > 0 and q*out+inc <= (q-1)*t


def bounded_side(size, vertices, arcs, inputs, budget_limit, accept):
    """Pages 6-7. Enumerate source sides dominating connected targets."""
    sink = size
    remaining = set(vertices)
    verts = sorted(remaining | {sink})
    arcs = arcs + [(u, sink) for u in sorted(inputs & remaining)]
    for root in sorted(inputs & remaining):
        stack = [(arcs, {root}, budget_limit)]
        while stack:
            current, forced, budget = stack.pop()
            value, R = largest_min_cut(verts, current, forced, sink)
            if value > budget:
                continue
            if len(inputs & R) <= budget_limit and accept(R):
                return R
            if not value:
                continue
            i = next(i for i, (u, v) in enumerate(current) if u in R and v not in R)
            target = current[i][1]
            if target != sink:
                stack.append((current, R | {target}, budget))
            stack.append((current[:i]+current[i+1:], R, budget-1))
    return None


def find_part(size, edges, inputs, excluded, K, q):
    """Return a useful set of at most qK inputs, or rule out one of <= K."""
    sink = size
    remaining = set(range(size))-excluded
    arcs = []
    for u, v in edges:
        a = sink if u in excluded else u
        b = sink if v in excluded else v
        if a != b:
            arcs.extend([(a, b)]*q + [(b, a)])
    return bounded_side(size, remaining, arcs, inputs, q*K,
                        lambda R: useful(edges, inputs, R, q))


def peel(size, edges, inputs, K, num=1, den=1):
    """Page 9 for rho=num/den. Remove parts only from the current graph."""
    assert 0 < num <= den and K >= 1
    remaining = set(range(size))
    parts = []
    while True:
        live = [(u, v) for u, v in edges if u in remaining and v in remaining]
        arcs = live + [(v, u) for u, v in live]

        def violates(A):
            t, out, inc = cut_stats(live, inputs, A)
            return den*(out+inc) < num*t

        R = bounded_side(size, remaining, arcs, inputs, 2*K-1, violates)
        if R is None:
            saving = sum(len(A & inputs)-cut_stats(edges, inputs, A)[1] for A in parts)
            return parts, remaining, saving
        parts.append(R)
        remaining -= R


def select(size, edges, inputs, K, q):
    excluded = set()
    parts, saving = [], 0
    while True:
        R = find_part(size, edges, inputs, excluded, K, q)
        if R is None:
            return parts, saving
        assert not excluded & R
        t, out, _ = cut_stats(edges, inputs, R)
        assert 1 <= t <= q*K and out < t
        parts.append(R)
        excluded.update(R)
        saving += t-out


def solve_from_wiring(n, gates, h):
    """Run the dyadic searches on page 14, with exhaustive fallback.

    This implements the polynomial guarantee on the stated families. On
    unrestricted circuits both the cut search and fallback can be costly.
    The second return value indicates whether the cut sufficed.
    """
    if n < 2 or not (0 <= h < n):
        raise ValueError("Expected n >= 2 and 0 <= h < n")
    K = (n-1).bit_length()
    args = (n+len(gates), wires(n, gates), set(range(n)), K)
    parts, _, g = max((peel(*args, den=1 << j) for j in range(K+1)),
                      key=lambda candidate: candidate[2])
    if g > h:
        return search(n, gates, parts, h)[0], True
    return next((x for x in range(1 << n) if evaluate(n, gates, x)), None), False


def subsets(A):
    for k in range(len(A)+1):
        for chosen in combinations(sorted(A), k):
            yield set(chosen)


def exact_cost(size, edges, inputs, K, limit=None):
    """Minimum crossing cost by brute force removal of sets of wires."""
    if limit is None:
        limit = len(edges)
    for count in range(limit+1):
        for deleted in combinations(range(len(edges)), count):
            lab = list(range(size))
            for j, (u, v) in enumerate(edges):
                if j not in deleted and lab[u] != lab[v]:
                    a, b = lab[u], lab[v]
                    lab = [a if i == b else i for i in lab]
            if max(Counter(lab[u] for u in inputs).values()) <= K:
                return count
    raise AssertionError("Specified cost was too small")


def test_search():
    # A -> B -> A, with interleaved vertices and three variable truth tables.
    cases = good = 0
    parts = [{0, 1, 3, 4, 6}, {2, 5}]
    for a, b, c in product(range(16), repeat=3):
        gates = [(0, 1, a), (4, 2, b), (5, 3, c)]
        accepted = {x for x in range(16) if evaluate(4, gates, x)}
        for h in (1, 2, 3):
            word, volume = search(4, gates, parts, h)
            assert volume > 1 << h and (word is None or word in accepted)
            if len(accepted) >= 16-(1 << h):
                assert word is not None
                good += 1
            cases += 1
    # One common bit can be read in both parts. Checks include a parity
    # and an order-sensitive two-state pass.
    shared = 0
    for a, b in product(range(16), repeat=2):
        for step in (lambda j, state, x: (state+x.bit_count()) % 2,
                     lambda j, state, x: (x.bit_count() & 1) if not j else state & (x >> 2)):
            gates = [(0, -1, a), (4, -1, b), (5, 3, 6)]
            for h in (2, 3):
                word, volume = search(4, gates, parts, h, 2, step)
                accepted = {x for x in range(16)
                            if evaluate(4, gates, x, step(1, step(0, 0, x & 11), x & 4))}
                assert word is None or word in accepted
                assert volume > 1 << h
                if len(accepted) >= 16-(1 << h):
                    assert word is not None
                shared += 1
    # A partial choice of parts, plus two copies of one wire.
    gates = [(0, 1, 8), (3, 3, 14), (4, 2, 14)]
    word, volume = search(3, gates, [{0, 1, 3}], 1)
    assert volume == 4 and word == 3
    return cases, good, shared


def test_separators():
    # All directed subgraphs on four inputs and two later vertices.
    # No fan-in constraint is needed for the graph inequalities.
    size = 6
    inputs = set(range(4))
    V = set(range(size))
    possible = [(u, v) for v in (4, 5) for u in range(v)]
    tests = optimizations = found = 0
    for edges in subsets(possible):
        edges = sorted(edges)
        for K in (1, 2):
            cost = exact_cost(size, edges, inputs, K)
            for q in (2, 3, 5):
                parts, saving = select(size, edges, inputs, K, q)
                assert (q*q-1)*saving >= (q-1)*len(inputs)-(q+1)*cost
                optimizations += 1
        # Compare feasibility with exhaustive search for every exclusion.
        q, K = 2, 2
        small = [A for A in subsets(V)
                 if 1 <= len(inputs & A) <= K and useful(edges, inputs, A, q)]
        for blocked in subsets(V):
            R = find_part(size, edges, inputs, blocked, K, q)
            if R is None:
                assert not any(A.isdisjoint(blocked) for A in small)
            else:
                assert R <= V-blocked and 1 <= len(R & inputs) <= q*K
                assert useful(edges, inputs, R, q)
                found += 1
            tests += 1
    return tests, found, optimizations


def test_peel():
    n, size = 4, 6
    inputs = set(range(n))
    possible = [(u, v) for v in (4, 5) for u in range(v)]
    tests = residual = expanded = 0
    for edges in subsets(possible):
        for K, den in product((1, 2, 3), (1, 2)):
            parts, W, saving = peel(size, edges, inputs, K, 1, den)
            peeled = n-len(inputs & W)
            assert all(1 <= len(inputs & A) <= 2*K-1 for A in parts)
            assert sum(map(len, parts))+len(W) == size
            assert (2*K-1)*saving >= peeled and den*saving >= (den-1)*peeled
            live = [(u, v) for u, v in edges if u in W and v in W]
            for A in subsets(W):
                t, out, inc = cut_stats(live, inputs, A)
                if 1 <= t <= K:
                    assert den*(out+inc) >= t
                    residual += 1
            expanded += (len(W & inputs) == n)
            tests += 1
    # Actual transcript search with parts returned by each graph procedure.
    gates = [(0, 1, 6), (2, 3, 6), (4, 5, 14)]
    edges = wires(n, gates)
    for parts in (peel(7, edges, inputs, 3)[0], select(7, edges, inputs, 3, 3)[0]):
        g = sum(len(A & inputs)-cut_stats(edges, inputs, A)[1] for A in parts)
        assert g > 0
        word, volume = search(n, gates, parts, g-1)
        assert volume >= 1 << g
        if word is not None:
            assert evaluate(n, gates, word)
    # End-to-end exercise on the OR chain and its zero counterpart.
    for n in range(4, 10):
        for table in (0, 14):
            chain = [(0, 1, table)]+[(n+j-2, j, table) for j in range(2, n)]
            witness, used = solve_from_wiring(n, chain, 0)
            assert used and (witness is None) == (table == 0)
    return tests, residual, expanded


def grid_edges(n, pairs, height):
    # First n-2*pairs input vertices are singletons.
    edges = []
    top = list(range(n-2*pairs))
    for j in range(pairs):
        u = n-2*pairs+2*j
        edges.extend([(u, n+j), (u+1, n+j)])
        top.append(n+j)
    size = n+pairs
    for _ in range(height):
        row = list(range(size, size+len(top)))
        edges.extend(zip(top, row))
        edges.extend(zip(row, row[1:]))
        top = row
        size += len(row)
    return size, edges


def test_grids():
    optima = []
    for K, pairs, extra in product((2, 3), (0, 1, 2), (0, 1)):
        n = K+2*pairs+extra
        size, edges = grid_edges(n, pairs, K)
        expected = n-pairs-K
        cost = exact_cost(size, edges, set(range(n)), K, expected)
        assert cost == expected
        optima.append(cost)
    # Verify the explicit inverse, all fiber sizes and the guard.
    words = cases = 0
    for n in range(4, 11):
        for pairs in range((n-2)//2+1):
            m, single = n-pairs, n-2*pairs
            mask = (1 << m)-1
            for height in (1, 2, 4, 8):
                freq = Counter()
                for x in range(1 << n):
                    u = x & ((1 << single)-1)
                    for j in range(pairs):
                        start = single+2*j
                        u |= (((x >> start) ^ (x >> (start+1))) & 1) << (single+j)
                    z = u
                    for _ in range(height):
                        for i in range(1, m):
                            z ^= (z << 1) & (1 << i)
                    inverse = z ^ ((z << height) & mask)
                    assert u == inverse and inverse.bit_count() <= x.bit_count()
                    freq[z] += 1
                    words += 1
                assert len(freq) == 1 << m and set(freq.values()) == {1 << pairs}
                cases += 1
    return optima, cases, words


def grouped_grid(groups, D):
    # groups gives the number of inputs in each column.
    n = sum(groups)
    edges = []
    top = []
    offset, size = 0, n
    for length in groups:
        head = offset
        for other in range(offset+1, offset+length):
            edges.extend([(head, size), (other, size)])
            head = size
            size += 1
        top.append(head)
        offset += length
    for _ in range(D):
        row = list(range(size, size+len(groups)))
        edges.extend(zip(top, row))
        edges.extend(zip(row, row[1:]))
        top = row
        size += len(row)
    return size, edges


def can_beat(edges, n, cap, target):
    # If a partial selection beats target, delete precisely its outgoing
    # wires. Each selected input now reaches only its own part. Intersecting
    # reachable sets of selected inputs must fit in a common part.
    for cost in range(n-target):
        for deleted in combinations(range(len(edges)), cost):
            for selected in combinations(range(n), target+cost+1):
                reaches = [{u} for u in selected]
                for i, (u, v) in enumerate(edges):  # topological order
                    if i not in deleted:
                        for A in reaches:
                            if u in A:
                                A.add(v)
                components = []
                for A in reaches:
                    joined = A.copy()
                    disjoint = []
                    for B in components:
                        if joined & B:
                            joined.update(B)
                        else:
                            disjoint.append(B)
                    components = disjoint + [joined]
                if all(len(A.intersection(selected)) <= cap for A in components):
                    return True
    return False


def test_groups():
    cases = words = 0
    for K in (2, 3, 4):
        for large in ([K], [K, 2], [K, K], [K, K, 2]):
            groups = [1]*K + large
            n, m = sum(groups), len(groups)
            size, edges = grouped_grid(groups, K)
            assert exact_cost(size, edges, set(range(n)), K, m-K) == m-K
            assert not can_beat(edges, n, K, n-m+K)
            cases += 1
            counts = Counter()
            for word in range(1 << n):
                x = word
                u = 0
                for i, length in enumerate(groups):
                    u |= ((x & ((1 << length)-1)).bit_count() & 1) << i
                    x >>= length
                assert u.bit_count() <= word.bit_count()
                counts[u] += 1
                words += 1
            assert len(counts) == 1 << m and set(counts.values()) == {1 << (n-m)}
    return cases, words


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Transcripts (ordinary runs, dense cases, shared runs):", test_search())
    print("Separators (searches, returned sets, comparisons with optimum):", test_separators())
    print("Peeling (runs, residual inequalities, all inputs left):", test_peel())
    print("Grid (optima, maps, inputs checked):", test_grids())
    print("Parity groups (full and partial optima, raw inputs):", test_groups())
    print("All checks passed.")


if __name__ == "__main__":
    main()
