"""Finite checks for Learning a change of coordinates from failed runs.

Run with Python 3.10+ and assertions enabled. search() takes a decision
and observation procedure, a move generator, and bounds m and r. Tapes
and observation words are nonnegative integers, least significant bit first.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

from check_escape import bias_num, modulus, mul, pack, parity, rank, rational_rank, tapes


def reduce_word(x, pivots):
    code = 0
    for j in sorted(pivots, reverse=True):
        if (x >> j) & 1:
            v, label = pivots[j]
            x ^= v
            code ^= label
    return x, code


def add(pivots, v):
    rem, label = reduce_word(v, pivots)
    if not rem:
        return False
    pivots[rem.bit_length()-1] = rem, label ^ (1 << len(pivots))
    return True


def encode(i, directions):
    word = 0
    for j, v in enumerate(directions):
        if i >> j & 1:
            word ^= v
    return word


def span(directions):
    return {encode(i, directions) for i in range(1 << len(directions))}


def common(m, records):
    """Compute each intersection modulo the previous space, then take its span."""
    first = next(iter(records.values()))
    pivots, order = {}, []
    for stage in range(1, m+1):
        previous = pivots.copy()
        sets = [{reduce_word(v, previous)[0] for v in obs} for obs in records.values()]
        available = set.intersection(*sets)
        for v in sorted(first):
            if reduce_word(v, previous)[0] in available and add(pivots, v):
                order.append((stage, v, previous))
        if len(pivots) in (len(previous), m):
            break
    return order, pivots


def list_words(m, r):
    assert isinstance(r, int) and r >= 1
    q = 2
    while q*q < 1024*m*m*r**5:
        q *= 2
    if (1 << m) <= q*q:
        yield from range(1 << m)
    else:
        yield from tapes(m, q, modulus(q))


def obstruction(records, pivots):
    start = next(iter(records))
    proof = {start}
    for v in records[start]:
        if reduce_word(v, pivots)[0]:
            proof.add(next(x for x, obs in records.items()
                           if all(reduce_word(w ^ v, pivots)[0] for w in obs)))
    return tuple(sorted(proof))


def search(m, r, run, propose, start=0):
    """Pages 3-5. A hit is unconditional. Interpret exhaustion under the promises.

    run(x) returns (accepted, observed word), with no observation needed on a hit.
    propose(x) returns a fixed finite iterable of new tapes for each failed x.
    Return the witness or None, the current basis, certificate tapes, and
    (number of evaluations, number of blocked corrections).
    """
    readings, records, charged = {}, {}, set()

    class Hit(Exception):
        pass

    def observe(x):
        if x not in readings:
            ok, word = run(x)
            if ok:
                raise Hit(x)
            assert 0 <= word < 1 << m
            readings[x] = word
        return readings[x]

    def changes(x):
        q = observe(x)
        delta = {0: x}
        for y in propose(x):
            delta.setdefault(q ^ observe(y), y)
        return delta

    try:
        base = observe(start)
        records[start] = tuple(changes(start))
        completed = set()
        while True:
            order, pivots = common(m, records)
            directions = tuple(v for _, v, _ in order)
            for target in list_words(len(order), r):
                # Full control uses fixed absolute targets, even if the basis changes.
                word = target if len(order) == m else base ^ encode(target, directions)
                if word in completed:
                    continue
                x = start
                for j in reversed(range(len(order))):
                    stage, v, previous = order[j]
                    rest, code = reduce_word(word ^ observe(x), pivots)
                    assert rest == 0 and not (code >> (j+1))
                    if not (code >> j & 1):
                        continue
                    delta = changes(x)
                    y = next((y for w, y in delta.items()
                              if reduce_word(v ^ w, previous)[0] == 0), None)
                    if y is None:
                        assert x not in records and (stage, v) not in charged
                        charged.add((stage, v))
                        records[x] = tuple(delta)
                        break
                    x = y
                else:
                    assert observe(x) == word
                    completed.add(word)
                    continue
                break
            else:
                cert = obstruction(records, pivots)
                return None, directions, cert, (len(readings), len(charged))
    except Hit as found:
        return found.args[0], (), (), (len(readings)+1, len(charged))


def check_routes():
    """Exhaust all directed move patterns on a two-bit cube."""
    D = range(4)
    cases = hits = restarts = 0
    for masks in product(range(8), repeat=4):
        def moves(x):
            return [x ^ (j+1) for j in range(3) if masks[x] >> j & 1]
        for accepted in (set(), {3}):
            R = set(D)-accepted
            observations = {x: {0} | {x ^ y for y in moves(x)} for x in R}

            # Brute-force closure independent of the basis implementation.
            U = {0}
            while True:
                A = set.intersection(*[{v ^ u for v in choices for u in U}
                                       for choices in observations.values()])
                enlarged = span(sorted(A))
                if enlarged == U:
                    break
                U = enlarged
            result = search(2, 4, lambda x: (x in accepted, x), moves)
            y, basis, cert, (_, charges) = result
            restarts += charges
            assert charges <= 6
            if y is None:
                W = span(basis)
                assert U <= W <= R and 0 in cert and len(cert) <= 4
                assert all(x in R for x in cert)
                for d in observations[0]-W:
                    assert any(all((v ^ d) not in W for v in observations[x]) for x in cert)
            else:
                assert y in accepted
                hits += 1
            cases += 1
    assert restarts > 0
    print(f"Moves: {cases} cases, {hits} witnesses, {restarts} blocked corrections")


def check_mixing():
    def perm(x):
        return x if not x & 1 else 1 | (x & 2) << 1 | (x & 4) >> 1
    def changes(x):
        return [x ^ (1 << j) for j in range(3)]
    rows = {x: {0} | {perm(y) ^ perm(x) for y in changes(x)} for x in range(8)}
    order, _ = common(3, rows)
    assert [s for s, v, _ in order] == [1, 1, 2]
    assert all(len({perm(x) ^ perm(x ^ u) for x in range(8)}) > 1 for u in (1, 2, 4))

    rng = Random(10917)
    cases = restarts = 0
    for n in range(3, 10):
        for _ in range(10):
            basis = [1 << i for i in range(n)]
            for j in range(4*n):
                a, b = rng.sample(range(n), 2)
                basis[a] ^= basis[b]
            pi = rng.sample(range(n), n)
            masks = [rng.getrandbits(1 << i) for i in range(n)]

            def read(x):
                z = pack(x >> j & 1 for j in pi)
                w = z ^ pack(masks[i] >> (z & ((1 << i)-1)) & 1 for i in range(n))
                return encode(w, basis)

            def moves(x):
                return [x ^ (1 << j) for j in range(n)]

            table = [read(x) for x in range(1 << n)]
            assert set(table) == set(range(1 << n))
            for goal in [None, rng.randrange(1 << n)]:
                x, basis_out, _, (_, charges) = search(
                    n, 1 << n, lambda x: (table[x] == goal, table[x]), moves)
                assert charges <= n*n
                if goal is None:
                    assert x is None and len(basis_out) == n
                else:
                    assert x is not None and table[x] == goal
                restarts += charges
                cases += 1
    assert restarts
    print(f"Mixed triangular observations: {cases} runs, {restarts} restarts, swap stages 1/1/2")


def check_large():
    # 36 observable directions in a 48-bit tape. The graph of nonzero
    # responses is not supplied to the search.
    m = 36

    def observe(x):
        z = x & ((1 << m)-1)
        word = z ^ ((z & (z >> 1)) << 4 & ((1 << m)-1))
        return (word & 7).bit_count() >= 2, word

    def allowed(x):
        return [x ^ (1 << j) for j in range(32)]

    # The first three bits are unchanged, so the restricted rank is at most 4.
    # A 32-dimensional space would miss the cardinality threshold in this
    # case. A hit is nevertheless verified directly on the selected space.
    hit, _, _, cost = search(m, 4, observe, allowed)
    assert hit is not None and observe(hit)[0]
    assert all(not observe(x)[0] for x in allowed(0))
    print(f"Partial control: 48-bit tape, {cost[0]} distinct evaluations, verified hit")


def check_density():
    low = high = 0
    D = 8
    for mask in range(1, (1 << D)-1):
        R = [x for x in range(D) if mask >> x & 1]
        a = R[0]
        S = {x ^ a for x in R}
        K = [[int(x ^ y in S) for x in S] for y in S]
        Z = [[1-v for v in row] for row in K]
        r, tau_num = rational_rank(K), sum(map(sum, Z))
        e = bias_num(R, D)
        assert e*e*1024*r**5 > len(R)**2
        if 2*len(R) <= D:
            low += 1
        else:
            high += 1
        if 4*len(R) > 3*D:
            miss = D-len(R)
            assert miss*D < 2*tau_num <= 2*(r+1)*miss*miss
            assert 4*(r+1)*tau_num > D*D
    print(f"Proper sets: {low} up to half, {high} above half")


def check_fields():
    # Check every polynomial sign of degree <= 2 on four bits against
    # the cubic graph over F2, and all degree-1 signs on the binary graphs.
    checked = 0
    for d, s in [(1, 1), (1, 2), (1, 3), (2, 1)]:
        q = 1 << s
        mod = modulus(q)
        n = s*(d+1)+1
        N = 1 << n
        graph = []
        for x in range(N//2):
            f = 1
            for j in range(d+1):
                f = mul(f, x >> (s*j) & (q-1), q, mod)
            graph.append((x << 1) ^ (f & 1))
        assert [y & ~1 for y in graph] == list(range(0, N, 2))
        mon = [pack((x & v) == v for x in range(N)) for v in range(N) if v.bit_count() <= d]
        graph_mask = sum(1 << x for x in graph)
        for word in span(mon):
            delta = abs(2*word.bit_count()-4*(word & graph_mask).bit_count())
            assert delta**(1 << d)*q <= N**(1 << d)*d
            checked += 1

    # Seven input bits. All degree-two signs at once by repeated
    # differences are unnecessary. Test the sharper bound over F4
    # with a deterministic sample of quadratic signs.
    rng = Random(109)
    q, mod = 4, modulus(4)
    for _ in range(128):
        p = [rng.randrange(2) for _ in range(128)]
        coeff = [s for s in range(128) if s.bit_count() <= 2 and p[s]]
        total = 0
        for x in range(128):
            f = mul(mul(x & 3, x >> 2 & 3, q, mod), x >> 4 & 3, q, mod) & 1
            value = (sum((x & s) == s for s in coeff) ^ (x >> 6) ^ f) & 1
            total += 1-2*value
        assert total**4*q <= 128**4*2
    print(f"Field products: {checked} exhaustive signs, 128 quadratic signs over F4")


def check_overlap():
    k = 3
    labels = range(1 << k)
    M = 1 << k
    assert {sum(parity(v & a) for a in labels) for v in range(1, M)} == {M//2}
    # Enumerate the majority outcomes. They have disjoint fair input blocks.
    def syndrome(mask):
        return encode(mask, labels)
    T = [t for t in labels if t.bit_count() <= 1]
    matrix = [[int((u ^ v) in T) for u in T] for v in T]
    assert rational_rank(matrix) <= M//2
    count = 0
    for mask in range(1 << M):
        f = syndrome(mask)
        for z in labels:
            assert ((z ^ f) ^ f) == z
            count += (z ^ f) in T
    assert 2*count == 1 << (M+k)

    # A larger example with the stated ell >= 16d^2 at d=1.
    ell = 17
    def read(w):
        mask = pack(((w >> (k+j*ell)) & ((1 << ell)-1)).bit_count() > ell//2
                    for j in labels)
        return (w & (M-1)) ^ syndrome(mask)
    def moves(w):
        return [w ^ (1 << i) for i in range(k)]
    assert all(read(1 << j) in T for j in range(k+ell*M))
    hit, _, _, _ = search(k, len(T), lambda w: (read(w) not in T, read(w)), moves)
    assert hit is not None and read(hit) not in T
    print(f"Overlapping readings: {count} rejected pairs, {M*ell+k}-bit run escaped")


def pack_set(n, s):
    if n < 4:
        return set(range(s))
    h = min(s.bit_length()-1, n-(4*n-1).bit_length())
    p, tail = divmod(s, 1 << h)
    dims = [h]*(p-1)+[j for j in range(h) if tail >> j & 1]
    assert len(dims) <= 1 << (n-h-1)
    target = set(range(1 << h))
    for j, dim in enumerate(dims):
        target.update((((j << 1) | 1) << h) ^ u for u in range(1 << dim))
    return target


def check_packing():
    count = 0
    for n in range(2, 11):
        for size in range(1, (1 << (n-2))+1):
            R = pack_set(n, size)
            assert len(R) == size and 0 in R and max(R) < 1 << n
            # The number of distinct rows bounds rank over every field.
            rows = {pack(x ^ y in R for y in R) for x in R}
            assert len(rows) <= 6*n+1
            count += 1
    print(f"Cardinality construction: {count} sizes through ten bits")


def ball(n, h):
    for j in range(min(n, h)+1):
        for positions in combinations(range(n), j):
            yield sum(1 << i for i in positions)


def hidden_list(n, r):
    """Pages 12-14. Rank is bounded at the image of the zero tape."""
    yield from ball(n, (r+1).bit_length()-1)


def check_hidden():
    cases = 0
    for code in range(128):
        # The three prefix tables occupy 1, 2 and 4 consecutive bits.
        def transform(x):
            return x ^ pack(code >> ((1 << j)-1 + (x & ((1 << j)-1))) & 1
                            for j in range(3))

        T = [transform(x) for x in range(8)]
        assert len(set(T)) == 8
        for mask in range(1, 255, 2):
            B = {T[x] for x in range(8) if mask >> x & 1}
            r = rank(pack((u ^ v ^ T[0]) in B for v in B) for u in B)
            dist = min(x.bit_count() for x in range(8) if T[x] not in B)
            assert r >= (1 << dist)-1
            assert any(T[x] not in B for x in hidden_list(3, r))
            cases += 1

    @lru_cache(None)
    def forced(n, mask):
        # Bit I says no strategy prescribing the coordinates in I avoids S.
        # Here the first coordinate is the most significant bit.
        if n == 0:
            return int(bool(mask))
        step = 1 << (n-1)
        a = forced(n-1, mask & ((1 << step)-1))
        b = forced(n-1, mask >> step)
        return (a | b) | ((a & b) << step)

    for mask in range(65536):
        assert forced(4, mask).bit_count() == mask.bit_count()
    print(f"Hidden triangular changes: {cases} rank bounds, 65536 prescription counts")


def check_half():
    rng = Random(10915)
    n, k, M = 128, 5, 512
    queries = [rng.getrandbits(n) for _ in range(M)]
    assert len(set(queries)) == M
    errors = [0]*M
    for j in range(n):
        low = (1 << j)-1
        votes = {}
        for x in queries:
            votes[x & low] = votes.get(x & low, 0) + (1 if x >> j & 1 else -1)
        for i, x in enumerate(queries):
            if (x >> j & 1) != (votes[x & low] > 0):
                errors[i] |= 1 << j
    h = M.bit_length()-1
    assert max(x.bit_count() for x in errors) <= h
    assert M*comb(2*k-1, k)*h**k < n**k
    for _ in range(1000):
        chosen = sum(1 << j for j in rng.sample(range(n), 2*k-1))
        if all((e & chosen).bit_count() < k for e in errors):
            break
    else:
        raise AssertionError("no selection found in the sample")
    patterns = 1 << (2*k-1)
    assert sum(x.bit_count() >= k for x in range(patterns)) == patterns//2
    print(f"Half density: {M} queries avoided with {chosen.bit_count()} selected positions")


def coefficients(k, d, read):
    """Recover the multilinear coefficients from readings of weight <= d."""
    values = {}
    for mask in ball(k, d):
        v = read(mask)
        sub = mask
        while sub:
            sub = (sub-1) & mask
            v ^= values[sub]
        values[mask] = v
    return values


def recover_shift(k, d, e, reference, observed):
    """Page 16. Return a shift and ambiguity basis, or None for inconsistency.

    Both sections have degree at most d in their k bits. Their values
    may pack several observed bits. Allow a discrepancy of degree <= e.
    """
    assert -1 <= e < d
    F = coefficients(k, d, reference)
    G = coefficients(k, d, observed)
    width = max(1, max(max(F.values()), max(G.values())).bit_length())

    def layer(poly, shift, j):
        # Pack all degree-j coefficients after translation by shift.
        out = 0
        for u in F:
            if u.bit_count() != j:
                continue
            out <<= width
            for t, c in poly.items():
                if t & u == u and not ((t ^ u) & ~shift):
                    out ^= c
        return out

    a, basis = 0, [1 << i for i in range(k)]
    for j in range(d, e, -1):
        target = layer(G, 0, j) ^ layer(F, a, j)
        base = layer(F, 0, j)
        pivots, independent, free = {}, [], []
        for v in basis:
            col = layer(F, v, j) ^ base
            rest, code = reduce_word(col, pivots)
            if rest:
                add(pivots, col)
                independent.append(v)
            else:
                free.append(v ^ encode(code, independent))
        rest, code = reduce_word(target, pivots)
        if rest:
            return None
        a ^= encode(code, independent)
        basis = free
    return a, basis


def check_shifts():
    def cyclic(z):
        return pack((z >> j) & (z >> ((j+1) % 6)) & 1 for j in range(6))

    rng = Random(10916)
    for shift in range(64):
        offset = rng.randrange(64)
        ans = recover_shift(6, 2, 0, cyclic, lambda z: cyclic(z ^ shift) ^ offset)
        assert ans == (shift, [])

    # Compare against a full truth-table transform, independent of layer().
    cases = empty = ambiguous = 0
    for k in (4, 5, 6):
        N = 1 << k
        for e in (-1, 0, 1):
            for i in range(12):
                mon = [t for t in ball(k, 3) if rng.getrandbits(1)]
                noise = [t for t in ball(k, e) if rng.getrandbits(1)]
                if i % 3 == 0:
                    noise.append(7)
                if i % 3 == 1:
                    mon = [t for t in mon if not t & 1]
                shift = rng.randrange(N)
                f = [sum(x & t == t for t in mon) & 1 for x in range(N)]
                g = [f[x ^ shift] ^ (sum(x & t == t for t in noise) & 1)
                     for x in range(N)]
                ans = recover_shift(k, 3, e, f.__getitem__, g.__getitem__)
                candidates = set() if ans is None else {ans[0] ^ t for t in span(ans[1])}
                if ans is not None:
                    assert len(candidates) == 1 << len(ans[1])
                expected = set()
                for s in range(N):
                    row = [g[x] ^ f[x ^ s] for x in range(N)]
                    for j in range(k):
                        for x in range(N):
                            if x >> j & 1:
                                row[x] ^= row[x ^ (1 << j)]
                    if all(not v or t.bit_count() <= e for t, v in enumerate(row)):
                        expected.add(s)
                assert candidates == expected
                empty += len(expected) == 0
                ambiguous += len(expected) > 1
                cases += 1
    assert empty and ambiguous
    print(f"Shifts: 64 cyclic, {cases} cubic cases, {empty} inconsistent, {ambiguous} ambiguous")


if __name__ == "__main__":
    check_routes()
    check_mixing()
    check_large()
    check_density()
    check_fields()
    check_overlap()
    check_packing()
    check_hidden()
    check_half()
    check_shifts()
