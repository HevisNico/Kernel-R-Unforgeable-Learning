"""Recover incidence from exact laws of three frames. Standard library only.

Each site keeps its state with probability rho and otherwise redraws its
entire state independently from pi. Edge letters are freshly sampled at every
frame. Only the simulator sees the ordered endpoints, channel and rates.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm, prod


def scaled(values):
    """Clear denominators once. All subsequent integer sums remain exact."""
    d = lcm(*(x.denominator for x in values))
    return [int(x*d) for x in values], d


def canonical(edges):
    """Cache isomorphic simulator queries. Preserve edge directions."""
    vertices = sorted({v for e in edges for v in e})
    return min(tuple(sorted((p[i], p[j]) for i, j in edges))
               for p in (dict(zip(vertices, order))
                         for order in permutations(range(len(vertices)))))


def observation_model(pi, w, rho):
    """Return a query on subsets of edges. No spectral formula is used."""
    q = len(pi)
    states = range(q)
    pairs = list(product(states, repeat=2))
    assert sum(pi) == 1 and min(pi) > 0 and 0 < rho < 1
    assert all(min(w(x, z)) >= 0 and sum(w(x, z)) == 1 for x, z in pairs)
    letters = range(len(w(0, 0)))
    mu = tuple(sum(pi[z]*w(0, z)[k] for z in states) for k in letters)
    for x in states:
        for k in letters:
            assert sum(pi[z]*w(x, z)[k] for z in states) == mu[k]
            assert sum(pi[z]*w(z, x)[k] for z in states) == mu[k]
    # Given the two states at each endpoint, the expected inner product
    # of the two centred one-hot reports is a Gram matrix entry.
    flat, dw = scaled([w(x, z)[k]-mu[k] for x, z in pairs for k in letters])
    f = {(x, z): flat[i*len(mu):(i+1)*len(mu)]
         for i, (x, z) in enumerate(pairs)}
    gram = [[sum(a*b for a, b in zip(f[x, z], f[y, t]))
             for z, t in pairs] for x, y in pairs]
    assert any(v != 0 for row in gram for v in row)
    weights = []
    for lag in (1, 2):
        s = rho**lag
        weights.append(scaled([pi[x]*(s*(x == y)+(1-s)*pi[y])
                               for x, y in pairs]))

    @lru_cache(None)
    def exact(edges):
        n = 1+max(max(e) for e in edges)
        assert n <= 4 and len(edges) <= 3
        totals = [0, 0]
        for assignment in product(range(q*q), repeat=n):
            g = prod(gram[assignment[i]][assignment[j]] for i, j in edges)
            if g:
                for k, (mass, _) in enumerate(weights):
                    totals[k] += g*prod(mass[i] for i in assignment)
        return tuple(F(total, d**n * dw**(2*len(edges)))
                     for total, (_, d) in zip(totals, weights))

    @lru_cache(None)
    def query(edges):
        return exact(canonical(edges))
    return query


def reconstruct(m, query):
    """Use only the number of columns and their lag-one and lag-two moments."""
    columns = range(m)
    c1, c2 = query((0,))
    assert 0 < c2 < c1
    rho_squared = c2/c1

    def fast(s):
        q1, q2 = query(s)
        assert min(q1, q2) >= 0
        # Square both sides to avoid extracting an approximate square root.
        return q2*q2 < rho_squared**3*q1*q1

    adjacent = {pair for pair in combinations(columns, 2) if not fast(pair)}
    centred_triples = set()
    exceptional = 0
    for triple in combinations(columns, 3):
        pairs = set(combinations(triple, 2))
        if not pairs <= adjacent:
            continue
        if fast(triple):
            centred_triples.add(triple)
        elif sum(query(pair)[0] > 0 for pair in pairs) == 1:
            centred_triples.add(triple)
            exceptional += 1
    stars = set()
    for pair in adjacent:
        star = set(pair)
        for t in centred_triples:
            if set(pair) <= set(t):
                star.update(t)
        stars.add(tuple(sorted(star)))
    result = Counter(stars)
    for i in columns:
        missing = 2-sum(i in s for s in stars)
        assert 0 <= missing <= 2
        if missing:
            result[(i,)] = missing
    return result, rho_squared, exceptional


def graphs():
    # Every nonempty directed orientation of a simple graph on four sites.
    pairs = list(combinations(range(4), 2))
    for signs in product((0, 1, -1), repeat=len(pairs)):
        edges = tuple(e[::s] for e, s in zip(pairs, signs) if s)
        if edges:
            yield edges
    # Check that triples can be combined into larger stars.
    yield tuple((0, i) if i % 2 else (i, 0) for i in range(1, 8))
    yield tuple((i, j) if (j-i) % 2 else (j, i)
                for i, j in combinations(range(6), 2))


def examples():
    binary = (F(1, 2),)*2
    four = (F(1, 4),)*4
    yield "binary difference", binary, lambda x, z: (int(x == z), int(x != z)), F(1, 2)

    def split(x, z):
        if (x == 0) == (z == 0):
            return F(2, 5), F(3, 5), 0
        return 0, 0, 1
    yield "skew split", (F(1, 2), F(1, 3), F(1, 6)), split, F(2, 5)

    def mixture(x, z):
        # The high bit is transported exactly. The low bit is noisy.
        return tuple(F((y//2 == (x ^ z)//2)*(1+2*(y % 2 == (x ^ z) % 2)), 4)
                     for y in range(4))
    yield "stochastic mixture", four, mixture, F(3, 4)

    def blind(x, z):
        # Each endpoint contributes a different hidden coordinate.
        bit = (x//2) ^ (z % 2)
        return 1-bit, bit
    yield "blind coordinates", four, blind, F(2, 3)

    def exceptional(x, z):
        # No state is active simultaneously as source and target.
        sign = (1, -1, 0, 0)[x]*(0, 0, 1, -1)[z]
        return F(1+sign, 2), F(1-sign, 2)
    yield "disjoint activity", four, exceptional, F(1, 3)


def two_frame_alias():
    """Compare every sign moment on six stable columns in two graphs."""
    rho = F(2, 3)
    states = list(product((-1, 1), (-1, 1), (0, 1), (0, 1)))
    pi = {x: (rho if x[2] == x[3] else 2-rho)/16 for x in states}
    assert sum(pi.values()) == 1

    def site_table(s):
        # Each directed edge emits a sign of mean a(source)b(target).
        table = {}
        for out, inc in product(range(4), repeat=2):
            value = F(0)
            for x, y in product(states, repeat=2):
                v = pi[x]*(s*(x == y)+(1-s)*pi[y])
                for i, u in enumerate((x, y)):
                    if out & (1 << i):
                        v *= u[0]*u[2]
                    if inc & (1 << i):
                        v *= u[1]*u[3]
                value += v
            table[out, inc] = value
        return table

    # Edge i starts at site i. The previous edge ends there.
    hexagon = (5, 0, 1, 2, 3, 4)
    triangles = (2, 0, 1, 5, 3, 4)

    def moment(table, prev, mask):
        return prod(table[mask[i], mask[j]] for i, j in enumerate(prev))

    table = site_table(rho)
    for mask in product(range(4), repeat=6):
        iid = prod((1, 0, 0, rho*rho/4)[k] for k in mask)
        assert moment(table, hexagon, mask) == moment(table, triangles, mask) == iid
    table = site_table(rho*rho)
    mask = (0, 0, 3, 3, 0, 0)
    a, b = [moment(table, prev, mask) for prev in (hexagon, triangles)]
    assert a != b
    print("Hexagon vs two triangles. All 4096 two-frame sign moments agree.")
    print("Lag-two moments for the same two columns:", a, "and", b)


if __name__ == "__main__":
    print("Model                 rho  graphs  exceptional triples")
    for name, pi, channel, rho in examples():
        simulator = observation_model(pi, channel, rho)
        exceptions = 0
        for num, edges in enumerate(graphs(), 1):
            decoded, s, count = reconstruct(len(edges),
                                             lambda ids: simulator(tuple(edges[i] for i in ids)))
            expected = Counter(tuple(i for i, e in enumerate(edges) if v in e)
                               for v in {u for e in edges for u in e})
            assert s == rho*rho and decoded == expected
            exceptions += count
        assert (exceptions > 0) == (name == "disjoint activity")
        print(f"{name:<22}{str(rho):<5}{num:>5}  {exceptions:>7}")
    two_frame_alias()
    print("All nonisolated stars and retention rates recovered.")
