"""Finite checks for Escaping the span of failed runs.

Run with Python 3.10+ and assertions enabled. Inputs are small enough to
enumerate independently. The algorithm for the gate order is in solve().
"""
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def insert(pivots, x):
    while x:
        j = x.bit_length()-1
        if j not in pivots:
            pivots[j] = x
            return True
        x ^= pivots[j]
    return False


def rank(rows):
    pivots = {}
    return sum(insert(pivots, x) for x in rows)


def rational_rank(rows):
    # Fraction-free elimination on small integer matrices.
    from math import gcd
    pivots = {}
    for row in rows:
        a = list(row)
        for j in sorted(pivots):
            if a[j]:
                b = pivots[j]
                a = [b[j]*u-a[j]*v for u, v in zip(a, b)]
                g = gcd(*a)
                if g:
                    a = [v//g for v in a]
        if any(a):
            pivots[next(i for i, v in enumerate(a) if v)] = a
    return len(pivots)


def pack(bits):
    return sum(int(x) << j for j, x in enumerate(bits))


def bias_num(A, D):
    return max(abs(sum(1-2*parity(x & v) for x in A)) for v in range(1, D))


def peel(U, A, D, eps_num):
    active = [a for a in A if any(x ^ a in U for x in U)]
    rows = [pack(x ^ a in U for a in active) for x in U]
    r = rank(rows)
    total = len(active)
    rounds = 0
    while active:
        candidates = [(sum(x ^ a in U for a in active), x) for x in U]
        k, x = min(pair for pair in candidates if pair[0])
        assert k*D <= len(A)*len(U)+eps_num*D
        active = [a for a in active if x ^ a not in U]
        rounds += 1
    assert rounds <= r
    assert total*D <= r*(len(A)*len(U)+eps_num*D)


def rank_checks():
    D = 8
    histories = bounds = 0
    rng = Random(1021)
    lists = [list(range(D)), list(range(1, D)), [0, 0, 1, 2, 4, 7]]
    lists += [[rng.randrange(D) for _ in range(10)] for _ in range(9)]
    for mask in range(1, 1 << D):
        R = [x for x in range(D) if mask >> x & 1]
        for A in lists:
            eps = bias_num(A, D)
            peel(set(R), A, D, eps)
            # h=(1,x) and optionally one product. Select actual basis rows.
            for use_product in range(2):
                h = {x: 1+2*x+16*int(use_product and (x & 3) == 3) for x in R}
                pivots = {}
                S = [x for x in R if insert(pivots, h[x])]
                W = [pack(h[x] >> j & 1 for x in R) for j in range(5)]
                Q = [pack(x ^ a not in R for x in R) for a in A]
                b = rank(W+Q)-rank(W)
                unsuccessful = sum(all(x ^ a in R for x in S) for a in A)
                assert unsuccessful*D <= (b+1)*(len(A)*len(R)+eps*D)
                for a, col in zip(A, Q):
                    if rank(W+[col]) == rank(W) and all(x ^ a in R for x in S):
                        assert not col
                histories += 1
            j = sum(a in R for a in A)
            for anchor in R:
                k = rank(pack(x ^ y ^ anchor in R for y in R) for x in R)
                assert j*D <= k*(len(A)*len(R)+eps*D)
                bounds += 1
    print(f"Deletion: {255*len(lists)} cases, {histories} history bounds, {bounds} anchors")


def spectral_checks():
    checked = 0
    D = 8
    for mask in range(1, 1 << D, 2):
        R = [x for x in range(D) if mask >> x & 1]
        Z = [[int(x ^ y not in R) for y in R] for x in R]
        tau_num = sum(map(sum, Z))
        r = rational_rank(Z)
        for sm in range(1, 1 << len(R)):
            A = [x for i, x in enumerate(R) if sm >> i & 1]
            e = bias_num(A, D)
            assert tau_num*len(A)**2 <= r*e**2*D**2
            checked += 1

    # A subspace with outliers. Check the coset argument without assuming
    # a counterexample to the theorem. The list is deliberately biased.
    D = 512
    pairs = good = 0
    for tail in ([128], [129, 130], [128, 129, 256, 384]):
        R = set(range(128)) | set(tail)
        g = [sum(x ^ z not in R for x in R) for z in range(D)]
        tau = sum(g[x] for x in R)
        # Work with the measured defect. Exact closure is checked directly.
        H = {x for x in range(D) if 2*g[x] < len(R)}
        assert H == set(range(128)) and all((x ^ y) in H for x in H for y in H)
        E = R-H
        assert len(E)*len(R) <= 2*tau
        A = [1, 2, 3, 5]+list(tail)*5
        K = [[int(x ^ y in R) for y in R] for x in R]
        r = rational_rank(K)
        cosets = [[a for a in A if a//128 == j] for j in range(1, 4)]
        usable = [x ^ y for C in cosets for x in C for y in C if (x ^ y) in H & R]
        assert len(usable)*r >= sum(len(C)**2 for C in cosets)
        assert rational_rank([[int(x ^ h in E) for h in usable] for x in E]) <= r
        for h in usable:
            assert any(x ^ h in E for x in E)
            assert all((x ^ h in R) == (x ^ h in E) for x in E)
        sums = [x ^ y for x in A for y in A]
        assert bias_num(sums, D) == bias_num(A, D)**2
        assert len(usable)*D <= r*(len(E)*len(sums)+bias_num(sums, D)*D)
        pairs += len(sums)
        good += len(usable)
    print(f"Real estimate: {checked} lists inside R, {good} usable pairs among {pairs}")


def mul(a, b, q, mod):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= mod
    return out


def modulus(q):
    """First irreducible binary polynomial of degree log2(q), by trial division."""
    def divides(f, g):
        while f.bit_length() >= g.bit_length():
            f ^= g << (f.bit_length()-g.bit_length())
        return not f
    assert q >= 2 and q & (q-1) == 0
    stop = 1 << (1+(q.bit_length()-1)//2)
    return next(f for f in range(q+1, 2*q, 2)
                if not any(divides(f, g) for g in range(2, stop)))


def tapes(n, q, mod):
    for u in range(q):
        powers = [1]
        for _ in range(n-1):
            powers.append(mul(powers[-1], u, q, mod))
        for v in range(q):
            yield pack(parity(b & v) for b in powers)


def find_escape(n, r, accepts):
    """Return a verified witness, or None if the list has no hit.

    The no-hit conclusion requires the promise in Theorem 1 or a full scan.
    Input coordinate i is bit i of an integer. The rank bound r is integral.
    """
    assert n >= 0 and isinstance(r, int) and r >= 1
    q = 2
    while q*q < 1024*n*n*r**5:
        q *= 2
    candidates = range(1 << n) if q*q >= 1 << n else tapes(n, q, modulus(q))
    return next((x for x in candidates if accepts(x)), None)


def try_changes(n, B, samples, accepts):
    """Page 3, for a bound B on the quotient and rho < 1/(2*(B+1))."""
    assert n >= 0 and B >= 0 and samples
    q = 2
    while q < 2*n*(B+1):
        q *= 2
    if n == 0:
        return 0 if accepts(0) else None
    for step in tapes(n, q, modulus(q)):
        for x in samples:
            if accepts(x ^ step):
                return x ^ step
    return None


def list_checks():
    data = []
    for q, mod in [(2, 3), (4, 7), (8, 11), (16, 19), (32, 37)]:
        n = min(q, 9)
        assert all({mul(i, j, q, mod) for j in range(q)} == set(range(q))
                   for i in range(1, q))
        assert modulus(q) == mod
        A = list(tapes(n, q, mod))
        # The root bound can be strict. In order 32 the Frobenius orbits
        # have size 1 or 5, with only two fixed points. Eight roots cannot
        # occur for a binary polynomial of degree eight, but seven can.
        actual = bias_num(A, 1 << n)
        assert actual <= (n-1)*q
        assert actual == (7 if q == 32 else n-1)*q
        if q <= 8:
            graph = [x+q*y+q*q*mul(x, y, q, mod) for x, y in product(range(q), repeat=2)]
            assert bias_num(graph, q**3) == q
            S = set(graph)
            assert rational_rank([[int(x ^ y in S) for x in graph] for y in graph]) == q+2
        data.append(len(A))
    # A rank-one rejected subspace. The test only sees the predicate.
    n = 48
    witness = find_escape(n, 1, lambda x: parity(x & 0x924931247F22))
    assert witness is not None and parity(witness & 0x924931247F22)
    assert find_escape(5, 1, lambda x: False) is None
    # The affine plane of rejections is spanned by three recorded tapes.
    s = [0, 1, 2]
    assert try_changes(n, 0, s, lambda x: x >= 4) >= 4
    print("Witness search: 48-bit subspace and history tests, five-bit empty case")
    print(f"Power construction: {data} entries, multiplication graphs of orders 2, 4, 8")


def limits():
    for m in range(1, 6):
        q = 1 << m
        R = {x+q*y for x, y in product(range(q), repeat=2) if parity(x & y)}
        assert bias_num(R, q*q)*(q-1) == len(R)
        for a in sorted(R)[:3]:
            assert rank(pack(x ^ y ^ a in R for y in R) for x in R) <= 2*m+2
    checks = 0
    for m in range(1, 4):
        q = 1 << m
        graph = {x+q*y+q*q*(x & y) for x, y in product(range(q), repeat=2)}
        # Sweep even the offsets that are outside the graph.
        for a in range(q**3):
            assert rank(pack(x ^ y ^ a in graph for y in graph) for x in graph) >= q
            assert {x ^ (q*q*((x % q) & ((x//q) % q))) for x in graph} == set(range(q*q))
            checks += 1
    print(f"Limits: 5 inner products, {checks} offsets of coordinatewise graphs")

def coordinates(n, circuit):
    # Raw operand rows enter a growing basis. Save each linear combination.
    pivots = {}
    seen = 0

    def add(row):
        nonlocal seen
        code = 0
        while row:
            j = row.bit_length()-1
            if j in pivots:
                v, w = pivots[j]
                row ^= v
                code ^= w
            else:
                bit = 1 << seen
                seen += 1
                pivots[j] = row, code ^ bit
                return bit
        return code

    program = []
    b = 0
    for A, B in circuit:
        # Operand = (raw input form, mask on previous products and leading one).
        start = seen
        U, V = (add(A[0]), A[1]), (add(B[0]), B[1])
        if seen > start and U[0] < 1 << start:
            U, V = V, U
        if seen > start:
            assert U[0] == 1 << start
        else:
            b += 1
        program.append((U, V, start, seen-start))
    free = seen
    standard = [add(1 << i) for i in range(n)]
    assert seen == n
    return program, free, standard, b


def bit(operand, x, history):
    return parity(x & operand[0]) ^ parity(history & operand[1])


def evaluate(circuit, output, x):
    history = 1
    for i, (A, B) in enumerate(circuit):
        history |= (bit(A, x, history) & bit(B, x, history)) << (i+1)
    return bit(output, x, history)


def solve(n, circuit, output):
    program, free, standard, b = coordinates(n, circuit)
    m = len(circuit)
    # Only the support of a state contributes nonzero squarefree monomials.
    # Assign monomial indices lazily, sharing one dictionary per stage.
    def reduce_states(states, degree):
        pivots, indices, choices = {}, {}, []
        for x, history in states:
            state = x | ((history >> 1) << n)
            support = [i for i in range(n+m) if (state >> i) & 1]
            features = 0
            for j in range(min(len(support), degree)+1):
                for I in combinations(support, j):
                    features |= 1 << indices.setdefault(I, len(indices))
            if insert(pivots, features):
                choices.append((x, history))
        return choices

    states = [(0, 1)]
    degree = b+1
    for i, (A, B, start, k) in enumerate(program):
        extended = []
        for x, history in states:
            for branch in range(1 << k):
                z = x
                if k:
                    z |= (branch ^ parity(A[1] & history)) << start
                    assert bit(A, z, history) == (branch & 1)
                y = bit(A, z, history) & bit(B, z, history)
                extended.append((z, history | (y << (i+1))))
        degree -= (k == 0)
        states = reduce_states(extended, degree)
    assert degree == 1
    for j in range(free, n):
        states = reduce_states([(x | (u << j), h) for x, h in states for u in (0, 1)], 1)
    for z, h in states:
        x = pack(parity(z & v) for v in standard)
        if bit(output, x, h):
            assert evaluate(circuit, output, x)
            return x
    return None


def circuit_checks():
    rng = Random(91109)
    counts = [0]*5
    yes = 0
    for _ in range(440):
        n = rng.randrange(1, 8)
        m = rng.randrange(5)

        def operand(i):
            return rng.randrange(1 << n), rng.randrange(2 << i)

        circuit = [(operand(i), operand(i)) for i in range(m)]
        output = operand(m)
        counts[coordinates(n, circuit)[-1]] += 1
        y = solve(n, circuit, output)
        assert (y is not None) == any(evaluate(circuit, output, x) for x in range(1 << n))
        yes += y is not None
    for target in (0, 1):
        circuit = [((0, 1), (0, 1 << i)) for i in range(4)]
        counts[coordinates(3, circuit)[-1]] += 1
        assert (solve(3, circuit, (0, 16 ^ 1 ^ target)) is not None) == bool(target)
        yes += target
    # A rare accepting tape, found by propagating actual prefixes.
    n = 96
    chain = [((1, 0), (2, 0))]+[((0, 1 << i), (2 << i, 0)) for i in range(1, n-1)]
    assert coordinates(n, chain)[-1] == 0
    assert solve(n, chain, (0, 1 << (n-1))) == (1 << n)-1
    print(f"Gate algorithm: {counts} circuits by b, {yes} satisfiable, 96-bit unique tape found")


if __name__ == "__main__":
    rank_checks()
    spectral_checks()
    list_checks()
    limits()
    circuit_checks()
