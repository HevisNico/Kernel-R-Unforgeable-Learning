"""Finite checks for One port, two flows. Python 3.10+, standard library.

Pass --graph to include both 436,266-port regular M2 replays.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import chain, combinations, product
from random import Random


def next_power(p, n):
    m = p
    while m <= n:
        m *= p
    return m


def mgg(r):
    # Keep one oriented edge per forward transform, omitting loops.
    arcs = []
    for a, b in product(range(r), repeat=2):
        v = a * r + b
        for c, d in ((a + 2 * b, b), (a + 2 * b + 1, b), (a, b + 2 * a), (a, b + 2 * a + 1)):
            u = c % r * r + d % r
            if u != v:
                arcs.append((v, u))
    return arcs


def components(n, E, removed=()):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(E):
        if i not in removed:
            adj[u].append((v, i, 1))
            adj[v].append((u, i, -1))
    seen = set()
    for r in range(n):
        if r in seen:
            continue
        seen.add(r)
        V, T = ([r], [])
        for u in V:
            for v, i, s in adj[u]:
                if v not in seen:
                    seen.add(v)
                    V.append(v)
                    T.append((u, v, i, s))
        yield (V, T)


def divergence(n, E, x, M):
    d = [0] * n
    for (a, b), c in zip(E, x):
        d[a] += c
        d[b] -= c
    return [v % M for v in d]


def solve_flow(E, b, M, defect=None, fixed=None, free=None):
    """Solve on a spanning forest. Unspecified chords start at zero."""
    n = len(b)
    fixed = fixed or {}
    x = [0] * len(E)
    for i, w in {**(free or {}), **fixed}.items():
        x[i] = w
    t = list(b)
    if defect is not None:
        t[defect] -= sum(b)
    d = divergence(n, E, x, M)
    residual = [(u - v) % M for u, v in zip(t, d)]
    for V, T in components(n, E, fixed):
        for u, v, i, s in reversed(T):
            x[i] = (x[i] - s * residual[v]) % M
            residual[u] = (residual[u] + residual[v]) % M
        if residual[V[0]]:
            return None
    assert divergence(n, E, x, M) == [v % M for v in t]
    return x


def marginal(E, b, M, r, U, S):
    """Count projections of uniform flows by enumerating the free chords."""
    forest = {i for _, T in components(len(b), E, U) for _, _, i, _ in T}
    chords = sorted(set(range(len(E))) - forest - set(U))
    d = Counter()
    for vals in product(range(M), repeat=len(chords)):
        x = solve_flow(E, b, M, r, U, dict(zip(chords, vals)))
        assert x is not None
        d[tuple(x[i] for i in S)] += 1
    return d


def test_local():
    # Two five-cycles joined by a bridge. A pin on a cycle removes one free chord.
    E = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5 + (i - 4) % 5) for i in range(5, 10)] + [(4, 5)]
    # Keep observations that leave a component larger than half the graph.
    total = 0
    for M in (4, 9):
        b = [-1, 2, -1, 0, 1, -1, 0, 0, 2, 1]
        for U in ({}, {1: 1}, {7: 2}):
            for k in range(4):
                for S in combinations(sorted(set(range(len(E))) - set(U)), k):
                    V = max(components(len(b), E, set(U) | set(S)), key=lambda t: len(t[0]))[0]
                    if len(V) <= 5:
                        continue
                    d = marginal(E, b, M, V[0], U, S)
                    assert sum(d.values()) == M ** (2 - len(U))
                    for r in V[1:]:
                        assert marginal(E, b, M, r, U, S) == d
                        total += 1
    return total


def test_bezout():
    # Two four-cycles joined by two edges, with the same pins in both laws.
    E = [(i, (i + 1) % 4) for i in range(4)] + [(i, 4 + (i - 3) % 4) for i in range(4, 8)] + [(0, 4), (2, 6)]
    n = 8
    P, Q = (16, 9)
    U = {1: 1, 5: 2}
    H = 4
    a = [int(i < H) for i in range(n)]

    def charges(W):
        z = [1, 0] + [int(i < W - 1) for i in range(n - 2)]
        return [[z[i] - a[i] + int(i == 3) * j for i in range(n)] for j in (0, 1)]

    # Place the sole defect in the layer with modulus M.
    tables = []
    for j, M in enumerate((P, Q)):
        b = charges(H - 1 + j)
        exact = solve_flow(E, b[1 - j], (Q, P)[j], fixed=U)
        assert exact is not None
        defect = b[j]
        assert sum(defect) in (-1, 1) and solve_flow(E, defect, M, fixed=U) is None
        T = {}
        for h in range(3):
            for S in combinations(sorted(set(range(len(E))) - set(U)), h):
                V = max(components(n, E, set(U) | set(S)), key=lambda t: len(t[0]))[0]
                if len(V) <= n // 2:
                    continue
                counts = marginal(E, defect, M, V[0], U, S)
                assert sum(counts.values()) == M
                T[S] = Counter()
                for values, weight in counts.items():
                    pair = tuple((u, exact[i]) if j == 0 else (exact[i], u)
                                 for i, u in zip(S, values))
                    T[S][pair] += weight
        tables.append(T)
    assert 4 * P - 7 * Q == 1

    def combine(S):
        # Counter addition would silently remove nonpositive entries.
        A, B = (tables[0][S], tables[1][S])
        return {t: 4 * A[t] - 7 * B[t] for t in A.keys() | B.keys()}

    checks = 0
    for S in tables[0]:
        A = combine(S)
        assert sum(A.values()) == 1
        for k in range(len(S)):
            B = combine(S[:k] + S[k + 1:])
            C = Counter()
            for a, w in A.items():
                C[a[:k] + a[k + 1:]] += w
            assert C == Counter(B)
            checks += 1
    return checks


def test_coefficients():
    # Multiply powers of 1+T in F_p[T]/(T^M), including inverse exponents.
    checks = 0
    for p, M in ((2, 4), (2, 8), (2, 16), (3, 9), (3, 27)):
        A = [1] + [0] * (M - 1)
        powers = [A]
        for i in range(M):
            A = [(x + y) % p for x, y in zip(A, [0] + A[:-1])]
            powers.append(A)
        assert A == powers[0]
        for a, b in product(range(M), repeat=2):
            c = [sum(powers[a][j] * powers[b][i - j] for j in range(i + 1)) % p for i in range(M)]
            assert c == powers[(a + b) % M]
            assert (c == A) == ((a + b) % M == 0)
            checks += 1
    return checks


def test_totals():
    cases = 0
    for n in range(4, 65):
        P, Q = (next_power(2, n), next_power(3, n))
        H = n // 2
        for e in range(n // 4 + 1):
            for W in range(n + 1):
                assert ((W - H) % P == 0 and (W - H + e) % Q == 0) == (W == H and e == 0)
                cases += 1
    return cases


class Circuit:
    """Build Boolean gate clauses and evaluate them on one assignment."""

    def __init__(self):
        self.val = [False]
        self.cnf = []
        self.one = self.bit(1)
        self.require(self.one)

    def bit(self, v):
        self.val.append(bool(v))
        return len(self.val) - 1

    def lit(self, x):
        return self.val[abs(x)] ^ (x < 0)

    def require(self, x):
        self.cnf.append((x, x, x))

    def gate(self, x, y, fn):
        z = self.bit(fn(self.lit(x), self.lit(y)))
        for i, j in product(range(2), repeat=2):
            self.cnf.append((-x if i else x, -y if j else y, z if fn(i, j) else -z))
        return z

    def xor(self, a, b):
        return self.gate(a, b, lambda x, y: x ^ y)

    def and_gate(self, a, b):
        return self.gate(a, b, lambda x, y: x & y)

    def or_gate(self, a, b):
        return self.gate(a, b, lambda x, y: x | y)

    def const(self, v, h):
        return [self.one if v >> j & 1 else -self.one for j in range(h)]

    def add(self, A, B, cin=None):
        assert len(A) == len(B)
        r = cin or -self.one
        W = []
        for a, b in zip(A, B):
            s = self.xor(a, b)
            W.append(self.xor(s, r))
            r = self.or_gate(self.and_gate(a, b), self.and_gate(s, r))
        return (W, r)

    def subtract(self, A, M):
        return self.add(A, [-v for v in self.const(M, len(A))], self.one)

    def modadd(self, A, B, M):
        C, r = self.add(A, B)
        if M == 1 << len(A):
            return C
        D, ok = self.subtract(C + [r], M)
        return [self.or_gate(self.and_gate(ok, y), self.and_gate(-ok, x)) for x, y in zip(C, D)]

    def valid(self):
        return all(any(self.lit(u) for u in c) for c in self.cnf)


def network(E, F, assignment, z, flows, moduli):
    """Build the gate CNF and return the wire for the first input bit."""
    assert assignment and len(F) <= len(z)
    assert len(moduli) == len(flows) == 2 and all(len(row) == len(E) for row in flows)
    C = Circuit()
    n = len(z)
    X = [0] + [C.bit(v) for v in assignment]
    Z = [C.bit(v) for v in z]
    H = n // 2
    for j, M in enumerate(moduli):
        h = (M - 1).bit_length()
        inp = [[] for _ in z]
        out = [[] for _ in z]
        for (u, v), value in zip(E, flows[j]):
            assert 0 <= value < (1 << h)
            row = [C.bit(value >> i & 1) for i in range(h)]
            if M != 1 << h:
                C.require(-C.subtract(row, M)[1])
            inp[v].append(row)
            out[u].append(row)
        for i in range(n):
            left = [Z[i]] + C.const(0, h - 1)
            if j and i < len(F):
                a, b, c = (X[abs(t)] if t > 0 else -X[-t] for t in F[i])
                fail = -C.or_gate(C.or_gate(a, b), c)
                left = C.modadd(left, [fail] + C.const(0, h - 1), M)
            r = C.const(int(i < H), h)
            for vec in inp[i]:
                left = C.modadd(left, vec, M)
            for vec in out[i]:
                r = C.modadd(r, vec, M)
            for a, b in zip(left, r):
                C.require(-C.xor(a, b))
    return (C, X[1])


def test_circuit():
    # Check carry boundaries, invalid symbols and a corrupted flow.
    cases = 0
    rng = Random(311)
    for M in (4, 8, 9, 16, 27):
        for a, b in product(range(M), repeat=2):
            C = Circuit()
            h = (M - 1).bit_length()
            ws = C.modadd(C.const(a, h), C.const(b, h), M)
            assert C.valid() and sum(int(C.lit(x)) << i for i, x in enumerate(ws)) == (a + b) % M
            cases += 1
        for a in range(1 << h):
            if M == 1 << h:
                continue
            C = Circuit()
            C.require(-C.subtract(C.const(a, h), M)[1])
            assert C.valid() == (a < M)
    for n in (4, 9):
        E = mgg(int(n ** 0.5))
        P, Q = (next_power(2, n), next_power(3, n))
        z = [int(i < n // 2) for i in range(n)]
        for turn in range(4):
            rng.shuffle(z)
            b = [v - int(i < n // 2) for i, v in enumerate(z)]
            g = [solve_flow(E, b, M, free={i: rng.randrange(M) for i in range(len(E))}) for M in (P, Q)]
            F = [(1, 1, 1)]
            for bit in (0, 1):
                C, x = network(E, F, [bit], z, g, (P, Q))
                assert C.valid() == bool(bit)
            g[0][0] = (g[0][0] + 1) % P
            assert not network(E, F, [1], z, g, (P, Q))[0].valid()
    return cases


def test_fourier():
    # Use None for a zero moment and an integer phase for a nonzero moment.
    E = list(combinations(range(5), 2)) + [(0, 5), (5, 1), (2, 6)]
    n = 7
    total = 0
    for M in (4, 9):
        b = [1, 0, 1, -1, 0, 1, 1]

        @lru_cache(None)
        def moment(a):
            support = {i for i, t in enumerate(a) if t}
            V = max(components(n, E, support), key=lambda t: len(t[0]))[0]
            assert len(V) > n // 2
            # Test every edge against the potential differences of a spanning tree.
            potential = [0] * n
            for u, v, i, s in next(components(n, E))[1]:
                potential[v] = (potential[u] - s * a[i]) % M
            if any((potential[u] - potential[v] - t) % M for (u, v), t in zip(E, a)):
                return None
            phases = {sum((p - potential[r]) * t for p, t in zip(potential, b)) % M for r in V}
            assert len(phases) == 1
            return phases.pop()

        A = [(0,) * len(E)] + [
            tuple(x if i == j else 0 for i in range(len(E)))
            for j in range(len(E)) for x in range(1, M)
        ]

        def cmp(a, c):
            return moment(tuple((u - v) % M for u, v in zip(a, c)))
        for a in A:
            assert cmp(a, a) == 0
            for c in A:
                ac = cmp(a, c)
                if ac is None:
                    continue
                for d in A:
                    cd = cmp(c, d)
                    if cd is not None:
                        assert (ac + cd) % M == cmp(a, d)
                        total += 1
        moment.cache_clear()
    return total


def test_pins():
    # Pin two edges and two filler bits. Switch which layer absorbs the defect.
    # The chosen edge deletion preserves connectivity.
    n = 16
    E = mgg(4)
    P, Q = (32, 27)
    H = 8
    U = {0, 1}
    assert len(list(components(n, E, U))) == 1
    total = 0
    for e in range(5):
        for u, v in product((0, 1), repeat=2):
            for h in range(2):
                W = H - h * e
                z = [u, v] + [int(i < W - u - v) for i in range(n - 2)]
                assert sum(z) == W
                for j, M in enumerate((P, Q)):
                    b = [z[i] - int(i < H) + j * int(i < e) for i in range(n)]
                    fixed = {0: M - 1, 1: 3}
                    x = solve_flow(E, b, M, None if j == h else 9, fixed)
                    assert x is not None and x[0] == M - 1 and (x[1] == 3)
                    assert (divergence(n, E, x, M) == [t % M for t in b]) == (j == h or e == 0)
                    total += 1
    return total


def test_regular():
    # Small replay on two vertices, independent of the asymptotic graph size.
    import regular_m2 as m2
    E = [(0, 1)]
    for bit in (0, 1):
        a = 1 if bit else -1
        C, mark = network(E, [(a, a, a)], [bit], [0, 1], ([3], [2]), (4, 3))
        assert C.valid()
        # Assign every logical variable from a known satisfying circuit evaluation.
        values = {'t': 1}
        for j, t in enumerate(C.val[1:], 1):
            values[j], values[-j] = (int(t), int(not t))
        for j, c in enumerate(C.cnf):
            k = next(i for i, literal in enumerate(c) if values[literal])
            for i, literal in enumerate(c):
                values['w', j, i] = int(i == k)
                values['r', j, i] = values[literal] - int(i == k)
            values['u', j] = int(k < 2)
        trace = {}
        g = m2.compile_graph(len(C.val) - 1, C.cnf, mark, trace)
        G = len(g)
        selected = bytearray(3 * G)
        for name, ids in trace.items():
            for i in ids:
                selected[i] = values[name]
        for j, T in enumerate(g):
            a, b = T[0]
            selected[2 * G + j] = 1 - selected[a] - selected[b]
        assert selected[-1] == 0
        assert list(selected[i] for i in g[-1][0]) == [bit, 1 - bit]
        assert sum(selected) == G
        # Replay both the original and the repaired order using only the supports.
        L = m2.lessons(g)
        p = L[-1][0]
        first = g[-1][0][1 - bit]
        assert p in L[first]

        def play(order):
            seen = bytearray(3 * G)
            written = bytearray(3 * G)
            count = 0
            for i in order:
                a, b, c = L[i]
                if not (seen[a] or seen[b] or seen[c]):
                    seen[a] = seen[b] = seen[c] = 1
                    written[i] = 1
                    count += 1
            assert count == G
            return written

        original = chain(range(2 * G, 3 * G - 1), range(2 * G), [3 * G - 1])
        repaired = chain(
            [first],
            (i for i in range(3 * G - 1) if selected[i] and i != first),
            (i for i in range(3 * G - 1) if not selected[i]),
        )
        assert play(original) == bytearray(2 * G) + bytearray([1]) * G
        assert play(repaired) == selected
        print('Regular M2 replay, bit', bit, 'clauses', len(C.cnf), 'ports', len(L), 'first writer', first)
        del g, L


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph', action='store_true', help='also replay both regular M2 examples')
    args = parser.parse_args()
    checks = [
        ('Global count equivalences', test_totals),
        ('Charges with pinned values', test_pins),
        ('Equal marginals after moving the defect', test_local),
        ('Signed integer projections', test_bezout),
        ('Compatible phase triples', test_fourier),
        ('Truncated coefficient products', test_coefficients),
        ('Modular addition pairs with CNF checks', test_circuit),
    ]
    for label, check in checks:
        print(label, check(), flush=True)
    if args.graph:
        test_regular()
