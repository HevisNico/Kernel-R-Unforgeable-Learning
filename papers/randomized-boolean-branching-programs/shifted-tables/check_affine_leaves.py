"""Exact finite checks for Affine leaves for rejecting prefixes.

Run with Python 3.10+ and assertions enabled. No dependencies.
Bit i of an integer encodes coordinate i, starting at zero.
"""
from collections import defaultdict
from itertools import combinations
from math import isqrt


def indices(a):
    while a:
        low = a & -a
        yield low.bit_length() - 1
        a ^= low


def parity(a):
    return a.bit_count() & 1


def rank(rows):
    basis = {}
    for a in rows:
        while a:
            i = a.bit_length()
            if i not in basis:
                basis[i] = a
                break
            a ^= basis[i]
    return len(basis)


def simple_graph(t, edges):
    adj = [0] * t
    for i, j in edges:
        if i != j:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return tuple(adj)


def square_graph(side):
    """Undirected support of the four maps and their inverses, minus loops."""
    edges = []
    for x in range(side):
        for y in range(side):
            v = x * side + y
            for b in (0, 1):
                edges.append((v, ((x + 2*y + b) % side)*side + y))
                edges.append((v, x*side + (y + 2*x + b) % side))
    return simple_graph(side*side, edges)


def products(adj, w):
    return sum(parity(adj[i] & w) << i for i in indices(w))


def cut_row(adj, u, w):
    """Row w_U^T A[U,complement U], padded back to all vertices."""
    out = 0
    for i in indices(w & u):
        out ^= adj[i]
    return out & ~u


def cut_rank(adj, u):
    return rank(adj[i] & ~u for i in indices(u))


def walsh(values):
    """Unnormalized transform on an integer table."""
    a = values.copy()
    step = 1
    while step < len(a):
        for low in range(0, len(a), 2*step):
            for i in range(low, low+step):
                a[i], a[i+step] = a[i] + a[i+step], a[i] - a[i+step]
        step *= 2
    return a


def layout(ranks, k):
    """Minimax dynamic program over monotone chains. Exponential in t."""
    cost = [0]
    parent = [0]
    for v in range(1, len(ranks)):
        best = min((max(cost[v ^ step], ranks[v]), v ^ step)
                   for step in range(1, v+1)
                   if step & ~v == 0 and step.bit_count() <= k)
        cost.append(best[0])
        parent.append(best[1])
    path = [len(ranks)-1]
    while path[-1]:
        path.append(parent[path[-1]])
    return cost[-1], path[::-1]


def reachable(ranks, k, height):
    """All reachable cuts allowing arbitrary backtracking."""
    seen = {0}
    queue = [0]
    for u in queue:
        for v, r in enumerate(ranks):
            if r <= height and v not in seen and (u ^ v).bit_count() <= k:
                seen.add(v)
                queue.append(v)
    return seen


def signs(ranks, k, b):
    """For b=0 we use only the trivial bound of one."""
    assert b > 0
    left = reachable(ranks, k, b-1)
    right = {u ^ (len(ranks)-1) for u in left}
    assert not left & right
    return [int(u in left) - int(u in right) for u in range(len(ranks))]


def all_graphs():
    graphs = cases = spectra = extensions = 0
    for t in range(1, 6):
        edges = list(combinations(range(t), 2))
        n = 1 << t
        for mask in range(1 << len(edges)):
            adj = simple_graph(t, [edges[i] for i in indices(mask)])
            graphs += 1
            q = [products(adj, w) for w in range(n)]
            assert all(not parity(x) for x in q)
            ranks = [cut_rank(adj, u) for u in range(n)]
            assert ranks == ranks[::-1]
            for u, r in enumerate(ranks):
                f = [1-2*parity(z & u) for z in q]
                assert max(map(abs, walsh(f))) == n >> r
                spectra += 1
            for k in range(1, t+1):
                cases += 1
                b, path = layout(ranks, k)
                assert path[0] == 0 and path[-1] == n-1
                assert n-1 in reachable(ranks, k, b)
                if not b:
                    continue
                sign = signs(ranks, k, b)
                for batch in range(n):
                    if batch.bit_count() > k:
                        continue
                    free = n-1 ^ batch
                    extension = {}
                    for u, r in enumerate(ranks):
                        if r < b:
                            assert extension.setdefault(u & free, sign[u]) == sign[u]
                    assert all(extension.get(free ^ v) == -s
                               for v, s in extension.items())
                    extensions += 1
    print(f"Simple graphs {graphs}, layout cases {cases}, cut spectra {spectra}.")
    print(f"Low-rank sign extensions checked {extensions}.")


def affine_flats(d):
    """Nonempty flats in a d-bit cube, each produced once."""
    zero = frozenset([0])
    spaces = {zero}
    queue = [zero]
    for space in queue:
        unused = set(range(1 << d))
        while unused:
            v = min(unused)
            coset = frozenset(v ^ a for a in space)
            unused -= coset
            yield coset
            bigger = space | coset
            if bigger not in spaces:
                queue.append(bigger)
                spaces.add(bigger)


def point_weights(ranks, q, k, b):
    """Integer weights representing the functional, with a common denominator."""
    n = len(q)
    t = n.bit_length()-1
    sign = signs(ranks, k, b)
    spectrum = []
    for u in range(n):
        spectrum.extend([sign[u]*a for a in
                         walsh([1-2*parity(z & u) for z in q])])
    weights = walsh(spectrum)
    scale = n**3
    assert sum(weights) == scale
    assert all(not a or parity(i >> t) for i, a in enumerate(weights))
    return weights, scale


def check_mass():
    """Enumerate all affine cells of the odd slice on three products."""
    t = 3
    n = 1 << t
    cells = list(affine_flats(2*t-1))
    assert len(set(cells)) == len(cells) == 2451

    # Decode the t-1 free bits of z and append its odd parity bit.
    def lift(x):
        return x | ((1 ^ parity(x >> t)) << (2*t-1))

    lifts = [[lift(x) for x in cell] for cell in cells]
    edges = list(combinations(range(t), 2))
    examined = conflicts = 0
    for mask in range(1, 8):
        adj = simple_graph(t, [edges[i] for i in indices(mask)])
        ranks = [cut_rank(adj, u) for u in range(n)]
        q = [products(adj, w) for w in range(n)]
        for k in range(1, t):
            b, _ = layout(ranks, k)
            if not b:
                continue
            weights, scale = point_weights(ranks, q, k, b)
            batches = [x for x in range(n) if x.bit_count() == k]
            for cell in lifts:
                examined += 1
                errors = [(i >> t) ^ q[i & (n-1)] for i in cell]
                if any(all(dx & batch for dx in errors) for batch in batches):
                    mass = sum(weights[i] for i in cell)
                    assert abs(mass) * (1 << b) <= scale
                    conflicts += 1
    print(f"Odd-slice flats {len(cells)}, tested {examined}, local conflicts {conflicts}.")


def affine(points):
    base = points[0]
    return len(points) == 1 << rank(x ^ base for x in points)


def check_certificates():
    """Construct the signed decomposition and balanced search on a five-cycle."""
    t = 5
    adj = simple_graph(t, [(i, (i+1) % t) for i in range(t)])
    n = 1 << t
    ranks = [cut_rank(adj, u) for u in range(n)]
    for k in range(1, t+1):
        b, path = layout(ranks, k)
        signed = defaultdict(list)
        functions = [[0]*(n*n) for _ in path[1:]]
        leaves = defaultdict(list)
        final_group = defaultdict(list)
        for w in range(n):
            q = products(adj, w)
            rows = [cut_row(adj, u, w) for u in path]
            for z in range(n):
                if not parity(z):
                    continue
                x = (z << t) | w
                values = [parity(z & u) ^ parity(r & w) for u, r in zip(path, rows)]
                assert values == [parity((z ^ q) & u) for u in path]
                total = 0
                for j, (a, c) in enumerate(zip(values, values[1:])):
                    if a != c:
                        assert (path[j+1] ^ path[j]) & (q ^ z)
                        step = path[j+1] ^ path[j]
                        # Either read both rows or linearize only the increment.
                        aux = w & step if step.bit_count() < ranks[path[j+1]] else rows[j+1]
                        signed[j, rows[j], aux, c-a].append(x)
                        functions[j][x] = c-a
                        total += c-a
                assert total == 1
                lo, hi = 0, len(path)-1
                answers = []
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    answers.append((rows[mid], values[mid]))
                    if values[mid]:
                        hi = mid
                    else:
                        lo = mid
                assert (path[hi] ^ path[lo]) & (q ^ z)
                leaves[tuple(answers)].append(x)
                # Keep the last k equations for one simultaneous check.
                transcript = []
                for i in range(t-k):
                    failed = (q ^ z) >> i & 1
                    transcript.append((w >> i & 1, failed))
                    if failed:
                        break
                else:
                    assert (q ^ z) >> (t-k)
                final_group[tuple(transcript)].append(x)
        mass = sum(sum(map(abs, walsh(f))) for f in functions)
        assert n*n*(1 << b) <= mass <= n*n*(1 << b)*(len(path)-1)
        cells = [*signed.values(), *leaves.values(), *final_group.values()]
        assert all(map(affine, cells))
        if b:
            weights, scale = point_weights(ranks, [products(adj, w) for w in range(n)], k, b)
            for cell in cells:
                assert abs(sum(weights[x] for x in cell)) * (1 << b) <= scale
        assert 1 << b <= len(final_group) <= 3*(1 << (t-k))-2
        assert 1 << b <= len(signed) <= (len(path)-1) * (1 << (b+min(k, b)+1))
        assert 1 << b <= len(leaves) <= 1 << ((b+1)*(len(path)-2).bit_length())
        print(f"Cycle k={k}, width {b}, signed terms {len(signed)}, "
              f"balanced leaves {len(leaves)}, final-group leaves {len(final_group)}.")


def circuit(m):
    """Build the full gate list. Bit 2*a+b of a table gives its output."""
    h = isqrt(m)
    n = m-h-1
    block = (m-1).bit_length()
    adj = square_graph(isqrt(h+1-8*block))
    t = len(adj)
    assert t >= 4 and m-t-n >= 8*block and n >= 4*block

    gates = []

    def gate(a, b, table):
        target = m+len(gates)+1
        assert 1 <= a < target and 1 <= b < target
        gates.append((a, b, table))
        return target

    zero = gate(1, 2, 0)
    threshold = [zero]*5  # Threshold indices start at one.
    blocks = []
    for lo, hi in [(1, n+1), (n+1, m-t+1)]:
        for i in range(lo, hi, block):
            end = min(i+block, hi)
            blocks.append((i, end))
            occupied = i
            for j in range(i+1, end):
                occupied = gate(occupied, j, 14)
            for j in range(4, 1, -1):
                both = gate(threshold[j-1], occupied, 8)
                threshold[j] = gate(threshold[j], both, 14)
            threshold[1] = gate(threshold[1], occupied, 14)
    v = gate(threshold[3], threshold[4], 6)
    out = threshold[3]
    listed = []
    for i, row in enumerate(adj):
        y = v
        for j in indices(row):
            y = gate(y, m-t+1+j, 6)
        z = gate(m-t+1+i, y, 8)
        listed.append(z)
        out = gate(out, z, 6)
    assert out == m+len(gates)
    return adj, gates, blocks, listed


def check_circuit():
    m = 50625
    h = isqrt(m)
    n = m-h-1
    adj, gates, blocks, listed = circuit(m)
    t = len(adj)
    assert len(gates) == m+6*len(blocks)+t+sum(map(int.bit_count, adj))+2
    assert len(gates) <= m+6*len(blocks)+9*t+2 < 5*m
    counts = [1, 0, 0, 0]
    for lo, hi in blocks:
        choices = (1 << (hi-lo))-1
        for j in range(3, 0, -1):
            counts[j] += counts[j-1]*choices
    zeros = (sum(counts[:3]) << t) + (counts[3] << (t-1))
    assert 0 < zeros <= (32*m**6 << t) <= 1 << h
    assert min(map(int.bit_count, adj)) > 0 and max(map(int.bit_count, adj)) <= 8

    def evaluate(active, w, formal=None):
        wires = bytearray(m+1)
        for i in active:
            wires[i] = 1
        for j in indices(w):
            wires[m-t+1+j] = 1
        override = {} if formal is None else {
            z: (formal >> i) & 1 for i, z in enumerate(listed)
        }
        for a, b, table in gates:
            bit = (table >> (2*wires[a] + wires[b])) & 1
            wires.append(override.get(len(wires), bit))
        return wires[-1], sum(wires[z] << i for i, z in enumerate(listed))

    patterns = [[], [1, 2], [1, n+1], [lo for lo, _ in blocks[:3]],
                [lo for lo, _ in blocks[:4]], list(range(n+1, m-t+1))]
    inputs = [0, 1, 3, (1 << t)-1, sum(1 << i for i in range(0, t, 3))]
    for active in patterns:
        occupied = sum(any(lo <= i < hi for i in active) for lo, hi in blocks)
        for w in inputs:
            f, z = evaluate(active, w)
            assert z == products(adj, w) ^ (w if occupied == 3 else 0)
            assert f == (int(occupied >= 3) ^ (parity(w) if occupied == 3 else 0))
    for z in inputs:
        f, formal = evaluate(patterns[-1], 3, z)
        assert formal == z and f == 1 ^ parity(z)
    print(f"Circuit m={m}, h={h}, prefix {n}, reserve {m-n-t}, products {t}.")
    print(f"Blocks {len(blocks)}, binary gates {len(gates)}, exact zeros {zeros}.")
    print(f"Actual evaluations {len(patterns)*len(inputs)}, formal overrides {len(inputs)}.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    all_graphs()
    check_mass()
    check_certificates()
    check_circuit()


if __name__ == "__main__":
    main()
