"""Algorithms and finite checks for The first failed equation in a replay.

Run with Python 3.10+ and assertions enabled. Inputs occupy low bits 0..n-1.
Other positions are labeled columns. A terminal mask selects the readout.
The solver assumes the replay and one-dimensional promises in the note.
"""
from itertools import combinations, combinations_with_replacement
from random import Random

from check_coordinates import add, ball, encode, reduce_word, span
from check_escape import modulus, mul, pack, parity, rank, tapes


def columns(rows, N):
    return [pack(x >> j & 1 for x in rows) for j in range(N)]


def recover(n, N, cols, ones):
    """Recover a rule for every non-input column using only the recorded rows."""
    known = list(range(n))
    rules = {}
    while len(known) < N:
        for i in reversed(range(n, N)):
            if i in rules:
                continue
            for a, b in combinations_with_replacement(known, 2):
                u, v = cols[a], cols[b]
                parts = [ones ^ (u | v), u & ~v, v & ~u, u & v]
                if all(cols[i] & p in (0, p) for p in parts):
                    rules[i] = a, b, pack(bool(cols[i] & p) for p in parts)
                    known.append(i)
                    break
            if i in rules:
                break
        else:
            raise ValueError("the table does not supply the promised gate order")
    return rules


def gate(row, rule):
    a, b, truth = rule
    pos = (row >> a & 1) + 2*(row >> b & 1)
    return truth >> pos & 1


def member(vector, basis):
    return reduce_word(vector, basis)[0] == 0


def cover(planes):
    """Return a minimum-dimensional subspace for this replay."""
    def extend(basis, left):
        for plane in planes:
            if any(member(v, basis) for v in plane):
                continue
            if left:
                for v in plane:
                    child = basis.copy()
                    assert add(child, v)
                    ans = extend(child, left-1)
                    if ans is not None:
                        return ans
            return None
        return basis

    for k in range(len(planes)+1):
        ans = extend({}, k)
        if ans is not None:
            return ans
    raise AssertionError("one parent per plane always suffices")


class Replay:
    def __init__(self, n, N, S, terminal):
        assert 1 <= n <= N and S and 0 < terminal < 1 << N
        assert all(not parity(s & terminal) for s in S)
        self.n, self.N, self.terminal = n, N, terminal
        col, ones = columns(S, N), (1 << len(S))-1
        self.rules = recover(n, N, col, ones)
        # Coordinate N of an expression is the constant one.
        self.saved, self.pivots, self.input_hit = {}, {}, None
        basis, labels = {}, [1 << N]
        assert add(basis, ones)
        for i in [*range(n), *self.rules]:
            rest, code = reduce_word(col[i], basis)
            if not rest:
                expr = encode(code, labels)
                if i < n:
                    self.input_hit = 0 if expr >> N else 1 << i
                    assert self.accepts(self.input_hit)
                    return
                self.saved[i] = expr
                continue
            assert add(basis, col[i])
            labels.append(1 << i)
            if i >= n:
                a, b, _ = self.rules[i]
                u, v = (col[j] ^ (ones if col[j] & 1 else 0) for j in (a, b))
                assert u and v and u != v
                self.pivots[i] = (u, v, u ^ v)

    def actual(self, x):
        row = x
        for i, rule in self.rules.items():
            row |= gate(row, rule) << i
        return row

    def accepts(self, x):
        return parity(self.actual(x) & self.terminal)

    def substitute(self, x):
        assert self.input_hit is None
        row, errors = x | (1 << self.N), 0
        for i, rule in self.rules.items():
            v = gate(row, rule)
            if i in self.saved:
                y = parity(self.saved[i] & row)
                errors |= (y ^ v) << i
                v = y
            row |= v << i
        return row ^ (1 << self.N), errors

    def leaves(self, U):
        # The origin and each individual basis change determine the two
        # parent slopes until the first product that is not affine.
        todo = [(0, tuple(1 << j for j in range(self.n)))]
        while todo:
            x, directions = todo.pop()
            base = self.substitute(x)[0]
            diffs = [base ^ self.substitute(x ^ d)[0] for d in directions]
            for i, plane in self.pivots.items():
                a, b, _ = self.rules[i]
                u, v = (pack(d >> j & 1 for d in diffs) for j in (a, b))
                if u and v and u != v:
                    split = next(s for s, w in zip((u, v, u ^ v), plane)
                                 if member(w, U))
                    j = split.bit_length()-1
                    step = directions[j]
                    keep = tuple(d ^ (step if split >> k & 1 else 0)
                                 for k, d in enumerate(directions) if k != j)
                    todo.extend([(x, keep), (x ^ step, keep)])
                    break
            else:
                assert self.n-len(directions) <= len(U)
                yield x, directions

    def solve(self):
        """Exact search. Return a checked tape, or None under the promises."""
        if self.input_hit is not None:
            return self.input_hit
        U = cover(self.pivots.values())
        for x, directions in self.leaves(U):
            for word in ball(len(directions), 2):
                y = x ^ encode(word, directions)
                if self.substitute(y)[1]:
                    assert self.accepts(y)
                    return y
        return None


def fixed_list(n, excess):
    """Page 4 with integer excess >= 0. No subspace is needed."""
    assert n >= 1 and excess >= 0
    q = 2
    while q < n << (excess+4):
        q *= 2
    if 1 << n <= q*q:
        yield from range(1 << n)
    else:
        yield from tapes(n, q, modulus(q))


def check_one(model, full):
    n = model.n
    assert all(model.actual(x) == y for x, y in enumerate(full))
    target = pack(parity(y & model.terminal) for y in full)
    hit = model.solve()
    assert (hit is not None) == bool(target)
    if hit is not None:
        assert target >> hit & 1
    if model.input_hit is not None:
        return 0, 0
    pseudo, errors = zip(*(model.substitute(x) for x in range(1 << n)))
    assert pack(bool(e) for e in errors) == target
    assert all(not parity(y & model.terminal) for y in pseudo)
    if target:
        first = next(j for j in model.saved if any(e >> j & 1 for e in errors))
        assert pack(e >> first & 1 for e in errors) == target
    U = cover(model.pivots.values())
    taken, active, total = set(), 0, 0
    for x, directions in model.leaves(U):
        offsets = span(directions)
        leaf = {x ^ v for v in offsets}
        assert not taken.intersection(leaf)
        taken.update(leaf)
        for v in offsets:
            for d in directions:
                assert pseudo[x] ^ pseudo[x ^ d] == pseudo[x ^ v] ^ pseudo[x ^ v ^ d]
        failures = sum(not (target >> y & 1) for y in leaf)
        if failures:
            assert 4*failures >= len(leaf)
            active += 1
        total += 1
    assert len(taken) == 1 << n and total <= 1 << len(U)
    assert active*(1 << n) <= (4 << len(U))*((1 << n)-target.bit_count())
    return len(U), total


def check_triples():
    # Four independent blocks. Every terminal has a private fair input,
    # so conditioning on their XOR leaves every three columns unchanged.
    n, N = 12, 20
    full = []
    terminal = sum(1 << (13+2*i) for i in range(4))
    for x in range(1 << n):
        y = x
        for i in range(4):
            a = (x >> (3*i) & 3) == 3
            b = a ^ (x >> (3*i+2) & 1)
            y |= (a + 2*b) << (12+2*i)
        full.append(y)
    S = [y for y in full if not parity(y & terminal)]
    assert len(S)*2 == len(full)
    assert rank(y | (1 << N) for y in full) == 1+rank(y | (1 << N) for y in S)
    a, b = columns(S, N), columns(full, N)
    for mask in ball(N, 3):
        assert 2*encode(mask, a).bit_count() == encode(mask, b).bit_count()
    model = Replay(n, N, S, terminal)
    k, leaves = check_one(model, full)
    print(f"Triple replay: {len(S)} failures, {len(model.pivots)} pivots, k={k}, {leaves} leaves")


def check_graphs():
    n = 4
    pairs = [sum(1 << i for i in e) for e in combinations(range(n), 2)]
    for graph in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if graph >> i & 1]
        optimum = min(x.bit_count() for x in range(1 << n) if all(x & e for e in edges))
        full = [x | (pack(x & e == e for e in edges) << n) for x in range(1 << n)]
        N = n+len(edges)+4
        model = Replay(n, N, full, 15 << (N-4))
        k, _ = check_one(model, full)
        assert k == optimum
    print("Graphs: 64 minimum subspaces agree with vertex cover")


def check_misc():
    # A missing input direction can be handled before any product.
    model = Replay(3, 3, [0, 3, 5, 6], 7)
    assert model.input_hit is not None
    check_one(model, list(range(8)))

    # Arbitrary core gates may reuse earlier wires. Add four independent
    # bits, each entering exactly one terminal XOR. Any three probes leave
    # at least one such bit unobserved, even after fixing all core inputs.
    rng = Random(109986)
    count, input_hits, sizes = 0, 0, set()
    for _ in range(120):
        n = 8
        pool = list(range(4))
        rules = []
        for j in range(rng.randint(3, 10)):
            a, b = rng.sample(pool, 2)
            rules.append((a, b, rng.choice([8, 6, 14, 2, 1, 7])))
            pool.append(n+j)
        for j in range(4):
            rules.append((rng.choice(pool[4:]), 4+j, 6))
        N = n+len(rules)
        terminal = 15 << (N-4)
        full = []
        for x in range(1 << n):
            y = x
            for i, g in enumerate(rules, n):
                y |= gate(y, g) << i
            full.append(y)
        S = [y for y in full if not parity(y & terminal)]
        assert len(S)*2 == len(full)
        assert rank(y | 1 << N for y in full) == 1+rank(y | 1 << N for y in S)
        model = Replay(n, N, S, terminal)
        k, _ = check_one(model, full)
        input_hits += model.input_hit is not None
        sizes.add(k)
        count += 1
    assert len(sizes) >= 3 and 0 < input_hits < count
    print(f"Mixed circuits: {count} cases, {input_hits} input relations, k={sorted(sizes)}")


def check_fixed_list():
    # The four linear coordinates define 16 equal leaves. A rejection
    # requires one of two leaves and one corner of the last two bits.
    n = 20
    masks = [0x1081, 0x2212, 0x0444, 0x18008, 1 << 18, 1 << 19]
    assert rank(masks) == len(masks)
    hits = count = 0
    for x in fixed_list(n, 0):
        word = pack(parity(x & a) for a in masks)
        hits += word not in (48, 63)
        count += 1
    assert count < 1 << n and count//2 <= hits < count
    print(f"Fixed list: {hits}/{count} hits on a 20-bit test with two occupied leaves")


def guard_row(b, v):
    # Four public bits and D = AND of those bits. The chosen C is the
    # weight-three ball. This tests the logical identity before masking.
    a0, a1 = 1, 0
    row = []
    for i in range(4):
        bit = b >> i & 1
        a0, keep, enter = (1 ^ bit)*a0, (1 ^ bit)*a1, bit*a0
        a1 = keep ^ enter
        row.extend([bit, 1 ^ bit, a0, keep, enter, a1])
    a = a0 ^ a1
    row.extend([a, 1 ^ a])
    y = 1
    for i in range(4):
        w = (b >> i & 1)*y
        u = v >> i & 1
        y = w ^ a*u
        row.extend([u, w, a*u, y])
    return (pack(row) << 2) | 2 | ((1 ^ a)*y)


def check_guard():
    P = [guard_row(b, v) for b in range(16) for v in range(16)]
    S = [guard_row(b, v) for b in range(15) for v in ball(4, 1)]
    assert all((guard_row(b, v) & 1) == (b == 15) for b in range(16) for v in range(16))
    r = rank(S)
    assert rank(y & ~1 for y in P) == r == rank(P)-1
    print(f"Logical guard: {len(S)} recorded rows, {len(P)} total, augmented ranks {r}/{r+1}")


def code_test():
    m = 32
    mod = modulus(m)
    # All projected polynomials of degree below three.
    generators = []
    for exp in range(3):
        for j in range(5):
            generators.append(pack(mul(1 << j, (1, x, mul(x, x, m, mod))[exp], m, mod) & 1
                                   for x in range(m)))
    basis, indep = {}, []
    for g in generators:
        if add(basis, g):
            indep.append(g)
    L = span(indep)
    assert min(y.bit_count() for y in L if y) > 6
    for mask in ball(m, 3):
        if mask:
            assert 2*sum(parity(mask & y) for y in L) == len(L)
    info = sum(1 << j for j in basis)
    lookup = {y & info: y for y in L}
    assert len(lookup) == len(L)
    guesses = [e for e in ball(m, 3) if e & info == e]
    rng = Random(109)
    points = [rng.getrandbits(m) for _ in range(96)]
    for y in sorted(L):
        for j in range(4):
            points.append(y ^ sum(1 << i for i in rng.sample(range(m), j)))
    for x in points:
        passes = 0
        for e in guesses:
            y = lookup[(x & info) ^ e]
            state = [1, 0, 0, 0]
            for i in range(m):
                z = (x ^ y) >> i & 1
                state = [((1 ^ z)*u) ^ (z*v) for u, v in zip(state, [0]+state)]
            passes += sum(state)
        assert passes == int(any((x ^ y).bit_count() <= 3 for y in L))
    print(f"Code: {len(L)} words, {len(guesses)} guesses per input, {len(points)} inputs")


if __name__ == "__main__":
    check_triples()
    check_graphs()
    check_misc()
    check_fixed_list()
    check_guard()
    code_test()
