"""Finite checks for Rank, stored prefixes and oracle separation.

Run with Python 3.10+ and assertions enabled. Tapes use low bits first.
The tests for the two costs do not assume that the order is known.
"""
from itertools import combinations, permutations, product
from math import comb, isqrt
from random import Random

from check_coordinates import ball, span
from check_escape import modulus, pack, parity, rank, rational_rank, tapes


def volume(n, r):
    h = min(n, (r+1).bit_length()-1)
    return sum(comb(n, i) for i in range(h+1))


def probes(n, r, w):
    """Page 2. A fixed list for a slice given integer upper bounds."""
    assert min(n, r, w) >= 1
    if volume(n, r) <= n*r*w:
        yield from ball(n, (r+1).bit_length()-1)
        return
    q = 2
    while q*q < 4096*n**4*w**2*r**5:
        q *= 2
    if 1 << n <= q*q:
        yield from range(1 << n)
        return
    # The first word of the power construction is zero.
    yield from tapes(n, q, modulus(q))


def known_order(n, s):
    """Short list for an increasing transformed acceptance test."""
    j = min(n, (2*s).bit_length())
    return [(1 << n) - (1 << j) + p for p in range(1 << j)]


def walsh(values):
    a = list(values)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for x in range(start, start+step):
                y = x+step
                a[x], a[y] = a[x]+a[y], a[x]-a[y]
        step *= 2
    return a


def check_costs():
    n = 3
    N = 1 << n
    cube = range(N)
    sets = [s for s in range(1 << N) if s.bit_count() == N//2]
    up = [s for s in sets if all(not (s >> x & 1) or s >> (x | y) & 1
                                 for x in cube for y in cube)]
    paths = [sum(1 << ((1 << j)-1 + (x & ((1 << j)-1))) for j in range(n))
             for x in cube]
    covers = []
    for mask in range(1 << N):
        covered = 0
        for x in cube:
            if mask >> x & 1:
                covered |= paths[x]
        covers.append((mask.bit_count(), covered))
    orders = [[pack(x >> j & 1 for j in pi) for x in cube] for pi in permutations(range(n))]
    # Record every possible pair (rank, cost) separately for each budget.
    possible = [{s: set() for s in sets} for _ in range(2)]
    cases = 0
    for marks in range(1 << (N-1)):
        s = min(size for size, union in covers if marks & union == marks)
        T = [x ^ pack(marks >> ((1 << j)-1 + (x & ((1 << j)-1))) & 1
                      for j in range(n)) for x in cube]
        assert set(T) == set(cube)
        norm = 0
        for v in range(1, N):
            spectrum = walsh(1-2*parity(T[x] & v) for x in cube)
            assert spectrum[0] == 0
            norm = max(norm, sum(map(abs, spectrum)))
        assert N <= norm <= N*(1+2*n*s)
        for a in up:
            assert any(a >> T[x] & 1 for x in known_order(n, s))
        for a in sets:
            B = {u for u in cube if not a >> u & 1}
            r = 1 if T[0] not in B else rational_rank(
                [[int((u ^ v ^ T[0]) in B) for v in B] for u in B])
            for pi in orders:
                actual = pack(a >> T[pi[x]] & 1 for x in cube)
                possible[0][actual].add((r, 1+s))
                possible[1][actual].add((r, (norm+N-1)//N))
                cases += 1
    # A decision algorithm on the all-zero path must hit every allowed set.
    tested = 0
    for costs, r, w in product(possible, range(1, 5), range(1, 6)):
        allowed = [a for a in sets if any(i <= r and j <= w for i, j in costs[a])]
        Q = min(h.bit_count() for h in range(1 << N) if all(h & a for a in allowed))
        D = min(volume(n, r), n*r*w)
        assert n+1 <= Q <= volume(n, r) and D <= Q**8
        hits = sum(1 << x for x in set(probes(n, r, w)))
        assert all(hits & a for a in allowed)
        tested += 1
    print(f"Costs: {cases} ordered cases, {tested} exact list optima")


def check_threshold():
    checks = 0
    for n in range(1, 129):
        V = 1
        for h in range(1, n+1):
            V += comb(n, h)
            M = isqrt(isqrt(isqrt(V)))
            assert M**8 <= V < (M+1)**8
            k = (h+1)//2
            assert 2*k-1 <= n and 1 << (2*k-2) < 1 << h
            # Integer upper bound on 16 log_2 M. The expression increases in M.
            b = (M**16-1).bit_length()
            assert M*comb(2*k-1, k)*b**k < (16*n)**k
            checks += 1
    print(f"Volume estimate: {checks} pairs of length and radius")


def prediction(n, trials):
    """Build the marked prefixes from a list of tested tapes."""
    marks = []
    for j in range(n):
        low = (1 << j)-1
        votes = {}
        for x in trials:
            p = x & low
            votes[p] = votes.get(p, 0) + (1 if x >> j & 1 else -1)
        marks.append({p for p, score in votes.items() if score > 0})
    return marks


def transform(x, marks):
    return x ^ pack((x & ((1 << j)-1)) in active for j, active in enumerate(marks))


def check_avoidance():
    rng = Random(109356)
    n, h, M = 512, 13, 1024
    k = (h+1)//2
    assert M**8 <= volume(n, (1 << h)-1)
    trials = list(ball(n, 1)) + [rng.getrandbits(n) for _ in range(M-n-1)]
    assert len(set(trials)) == M
    marks = prediction(n, trials)
    assert all(active <= {x & ((1 << j)-1) for x in trials}
               for j, active in enumerate(marks))
    errors = [transform(x, marks) for x in trials]
    assert all(y.bit_count() <= M.bit_length()-1 for y in errors)
    for _ in range(1000):
        positions = sum(1 << j for j in rng.sample(range(n), 2*k-1))
        if all((y & positions).bit_count() < k for y in errors):
            break
    assert all((y & positions).bit_count() < k for y in errors)
    assert sum(x.bit_count() < k for x in range(1 << (2*k-1))) == 1 << (2*k-2)

    # Make the label predicted on the all-zero transcript inactive.
    # Check both decisions and replay every queried tape on both sides.
    for decision in range(2):
        def oracle(side, x):
            return side != decision and (transform(x, marks) & positions).bit_count() >= k
        assert all(not oracle(side, x) for side in range(2) for x in trials)
        hit = 0
        for j, active in enumerate(marks):
            if (hit in active) != bool(positions >> j & 1):
                hit |= 1 << j
        assert transform(hit, marks) == positions and oracle(1-decision, hit)

    # The other construction uses the identity and at most 2M row types.
    j = (2*M-1).bit_length()
    blocked = {x & ((1 << j)-1) for x in trials}
    for p in range(1 << j):
        if len(blocked) < 1 << (j-1):
            blocked.add(p)
    assert len(blocked) == 1 << (j-1) and len(blocked) < 2*M
    assert all(x & ((1 << j)-1) in blocked for x in trials)
    print(f"Avoidance: {M} trials, two decisions, {len(blocked)} rejected prefixes")


def mask_support(m, t):
    """Page 5. Take distinct cosets of the seed space meeting the unit ball."""
    d = sum(comb(m, i) for i in range(t)).bit_length()
    columns = []
    for _ in range(m):
        forbidden = {0}
        for size in range(1, t):
            for subset in combinations(columns, size):
                word = 0
                for c in subset:
                    word ^= c
                forbidden.add(word)
        columns.append(next(c for c in range(1 << d) if c not in forbidden))
    generators = [pack(c >> i & 1 for c in columns) for i in range(d)]
    C = span(generators)
    return {x ^ a for x in C for a in ball(m, 1)}


def uniform_through(rows, n, t):
    # All low-weight nonconstant character means vanish iff all those
    # projections are uniform. Use integer counts, without rounding.
    hist = [0]*(1 << n)
    for x in rows:
        hist[x] += 1
    spectrum = walsh(hist)
    assert spectrum[0] == len(rows)
    assert all(not spectrum[v] for v in ball(n, t) if v)


def record(x, masks, z, b, m, t):
    # The last input block is the XOR of x and the other blocks.
    last = x
    out = 0
    for i, mask in enumerate(masks):
        out |= mask << (m*i)
        last ^= mask
    out |= last << (m*t)
    terminal = z | ((parity(z) ^ b) << t)
    return out | (terminal << (m*(t+1)))


def check_table():
    m = t = 3
    N = (m+1)*(t+1)
    U = mask_support(m, t)
    E = set(ball(m, 1))
    S = {record(x, u, z, 0, m, t) for x in E
         for u in product(U, repeat=t) for z in range(1 << t)}
    assert len(S) == len(E)*len(U)**t*(1 << t)
    assert not any(parity(row >> (m*(t+1))) for row in S)
    uniform_through(S, N, t)
    aug = 1 << N
    assert rank(y | aug for y in S) == N
    dims = []
    for active in (False, True):
        X = [set(), set()]
        for x in range(1 << m):
            b = int(active and x.bit_count() >= 2)
            for u in product(range(1 << m), repeat=t):
                for z in range(1 << t):
                    X[b].add(record(x, u, z, b, m, t))
        full = X[0] | X[1]
        assert S <= X[0] and len(full) == 1 << (N-1)
        assert len({y & ((1 << (N-1))-1) for y in full}) == len(full)
        assert len(X[1]) == active * (1 << (N-2))
        for group in X:
            if group:
                uniform_through(group, N, t)
        dims.append(rank(y | aug for y in full))
    assert dims == [N, N+1]
    print(f"Same {len(S)} failed rows, {N} columns, full ranks {dims[0]} and {dims[1]}")

    # A larger example checks sparse masks and the OR separately.
    m, ell = 12, 4
    U = mask_support(m, t)
    assert set(ball(m, 1)) <= U and len(U) < 1 << m
    uniform_through(U, m, t)
    def amplified(x):
        return any(((x >> (3*i)) & 7).bit_count() >= 2 for i in range(ell))

    assert all(not amplified(x) for x in ball(m, 1))
    failed = sum(not amplified(x) for x in range(1 << m))
    assert failed == 1 << (m-ell)
    print(f"Amplification: {len(U)} masks on {m} bits, {failed}/{1 << m} failures")


if __name__ == "__main__":
    check_costs()
    check_threshold()
    check_avoidance()
    check_table()
