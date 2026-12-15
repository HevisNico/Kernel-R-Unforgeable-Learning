#!/usr/bin/env python3
"""Finite checks for A5_inverse_restrictions.md. Run with Python 3.10+ and assertions."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, log2
from operator import xor
from random import Random


def raw_product(a, b):
    return reduce(xor, (a << i for i in range(b.bit_length()) if (b >> i) & 1), 0)


def rem(a, poly):
    while a.bit_length() >= poly.bit_length():
        a ^= poly << (a.bit_length() - poly.bit_length())
    return a


def mul(a, b, poly):
    return rem(raw_product(a, b), poly)


def power(a, e, poly):
    z = 1
    while e:
        if e & 1:
            z = mul(z, a, poly)
        a = mul(a, a, poly)
        e >>= 1
    return z


def inverse(a, poly):
    return power(a, (1 << (poly.bit_length()-1))-2, poly)


def basis_modulus(n):
    return (1 << n) | (1 << (n//2)) | 1


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for i in range(0, len(out), 2*step):
            for j in range(i, i+step):
                out[j], out[j+step] = out[j] + out[j+step], out[j] - out[j+step]
        step *= 2
    assert step == len(out)
    return out


def test_shifted_tables():
    # Compute correlations for every nonzero linear functional by a single transform.
    table = [inverse(x, 0x11B) for x in range(256)]
    assert len(set(table)) == 256
    checks = 0
    for b in (1, 2, 3):
        for offsets in combinations(range(8), b):
            hist = Counter(reduce(xor, (table[x ^ z] for z in offsets)) for x in range(256))
            coeffs = walsh(hist[x] for x in range(256))
            for c in coeffs[1:]:
                assert abs(c) <= (2*b-1)*16 + b
                checks += 1
    faces = 0
    for positions in combinations(range(6), 4):
        live = sum(1 << i for i in positions)
        for base in range(64):
            if base & live:
                continue
            points = [base ^ u for u in range(64) if u & live == u]
            for i, j in combinations(positions, 2):
                shifts = [0, 1 << i, 1 << j, (1 << i) ^ (1 << j)]
                hist = Counter(sum((table[x ^ z] & 1) << t for t, z in enumerate(shifts))
                               for x in points)
                coeffs = walsh(hist[v] for v in range(16))
                for mask in range(1, 16):
                    total = sum((-1)**sum(table[x ^ z] & 1 for t, z in enumerate(shifts)
                                          if mask >> t & 1) for x in points)
                    assert total == coeffs[mask]
                deviation = sum(abs(hist[v]-1) for v in range(16))
                assert deviation**2 <= sum(c*c for c in coeffs[1:])
                faces += 1
    return checks, faces


def fft_multiply(x, y, n):
    # Polynomial lists over an auxiliary binary field, low coefficient first.
    d = (2*n - 1).bit_length()
    f = {2: 7, 4: 0x13, 6: 0x43, 7: 0x83}[d]
    size = 1 << d
    assert all(mul(a, inverse(a, f), f) == 1 for a in range(1, size))

    def times(a, b):
        return mul(a, b, f)

    def evaluate(p, a):
        z = 0
        for c in reversed(p):
            z = times(z, a) ^ c
        return z

    spaces = [[0, 1]]
    for i in range(d):
        p = spaces[-1]
        assert [x for x in range(size) if evaluate(p, x) == 0] == list(range(1 << i))
        c = evaluate(p, 1 << i)
        nxt = [0]*(2*len(p)-1)
        for j, t in enumerate(p):
            nxt[2*j] ^= times(t, t)
            nxt[j] ^= times(t, c)
        spaces.append(nxt)

    def transform(poly, base, depth):
        if not depth:
            return poly
        half = 1 << (depth-1)
        sub = spaces[depth-1]
        rems = poly.copy()
        q = [0]*half
        for j in reversed(range(half)):
            q[j] = rems[half+j]
            for i, c in enumerate(sub):
                if c:
                    rems[j+i] ^= times(q[j], c)
        result = []
        for b in (base, base ^ half):
            scalar = evaluate(sub, b)
            entries = [rems[j] ^ times(q[j], scalar) for j in range(half)]
            result.extend(transform(entries, b, depth-1))
        return result

    def interpolate(values, base, depth):
        if not depth:
            return values
        half = 1 << (depth-1)
        sub = spaces[depth-1]
        left = interpolate(values[:half], base, depth-1)
        right = interpolate(values[half:], base ^ half, depth-1)
        scalar = inverse(evaluate(sub, half), f)
        q = [times(a ^ b, scalar) for a, b in zip(left, right)]
        y0 = evaluate(sub, base)
        out = [a ^ times(y0, b) for a, b in zip(left, q)] + [0]*half
        for i, c in enumerate(sub):
            if c:
                for j, z in enumerate(q):
                    out[i+j] ^= times(z, c)
        return out

    def encode(a):
        return transform([(a >> i) & 1 for i in range(size)], 0, d)

    vals = [times(a, b) for a, b in zip(encode(x), encode(y))]
    product_bits = interpolate(vals, 0, d)
    assert set(product_bits) <= {0, 1}
    full = sum(v << j for j, v in enumerate(product_bits))
    assert full == raw_product(x, y)
    return rem(full, basis_modulus(n))


def test_verifier():
    rng = Random(501209)
    count = 0
    for n in (2, 6, 18, 54):
        modulus = basis_modulus(n)
        for x in [0, 1, (1 << n)-1] + [rng.getrandbits(n) for _ in range(8)]:
            w = inverse(x, modulus)
            for y in (w, w ^ 1, rng.getrandbits(n)):
                z = fft_multiply(x, y, n)
                assert z == mul(x, y, modulus)
                assert (z == 1 or x == y == 0) == (w == y)
                count += 1
    return count

def test_formula_cut():
    # Negative edge signs, shared wires, pure side branches and XOR gates.
    rng = Random(501209)
    n = 4
    mask = (1 << (1 << n)) - 1
    inputs = [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]
    checks = 0

    def gate(op, a, b):
        return (a & b, a | b, a ^ b)[op]

    for size in (1, 3, 5, 9, 17, 33):
        for _ in range(80):
            desc = {}
            use = Counter()
            truth = inputs.copy()
            for v in range(n, n+size):
                # The chain input keeps every internal gate relevant to the DAG.
                a, b = v-1, rng.randrange(v)
                sa, sb = rng.choice((0, mask)), rng.choice((0, mask))
                op = rng.choice((0, 0, 1, 1, 2))
                desc[v] = (op, a, b, sa, sb)
                use.update((a, b))
                truth.append(gate(op, truth[a] ^ sa, truth[b] ^ sb))
            reuse = sum(max(0, use[v]-1) for v in desc)
            exc = sum(d[0] == 2 for d in desc.values())
            marked = {v for v in desc if use[v] > 1 or desc[v][0] == 2}
            cost = []

            # A pure expression is represented by (truth table, number of leaves).
            # A non-pure expression returns its reconstructed truth table.
            def pure(v, root):
                if v < n:
                    return inputs[v], 1
                if v in marked and not root:
                    return None
                op, a, b, sa, sb = desc[v]
                assert op != 2
                l, r = pure(a, False), pure(b, False)
                if l is None or r is None:
                    return None
                return gate(op, l[0] ^ sa, r[0] ^ sb), l[1]+r[1]

            def component(v):
                if v in marked:
                    return rebuilt[v]
                item = pure(v, True)
                if item is not None:
                    cost.append(item[1])
                    return item[0]
                path = []
                while v not in marked:
                    op, a, b, sa, sb = desc[v]
                    pa, pb = pure(a, False), pure(b, False)
                    if pa is None and pb is None:
                        t = gate(op, component(a) ^ sa, component(b) ^ sb)
                        break
                    if pa is None:
                        path.append((op, sa, pb[0] ^ sb, pb[1]))
                        v = a
                    else:
                        path.append((op, sb, pa[0] ^ sa, pa[1]))
                        v = b
                else:
                    t = rebuilt[v]
                if not path:
                    return t
                z0, z1 = 0, mask
                for op, sign, side, _ in reversed(path):
                    z0 = gate(op, z0 ^ sign, side)
                    z1 = gate(op, z1 ^ sign, side)
                cost.extend([sum(p[3] for p in path)]*2)
                return (z0 & (mask ^ t)) | (z1 & t)

            rebuilt = {}
            for v in sorted(marked):
                op, a, b, sa, sb = desc[v]
                rebuilt[v] = gate(op, component(a) ^ sa, component(b) ^ sb)
            assert component(n+size-1) == truth[-1]
            assert sum(cost) <= 4*size + 2
            assert len(cost) <= 10*reuse + 6*exc + 1
            checks += 1 << n
    return checks


def test_cut_records():
    # The two colours miss disjoint sets of three coordinates each.
    # Check the factorization and the box inequality for all colourings of
    # the internal gates of a circuit, including cycles between colours.
    n = 6
    points = range(1 << n)
    target = [(-1)**(inverse(x, basis_modulus(n)) & 1) for x in points]
    ops = [(0, 4), (6, 2), (1, 5), (7, 8), (9, 3), (10, 6)]
    vals = []
    for x in points:
        row = [(x >> j) & 1 for j in range(n)]
        for idx, (a, b) in enumerate(ops):
            row.append((row[a] ^ row[b]) if idx % 2 else (row[a] & row[b]))
        vals.append(row)
    box = sum(target[x]*target[x ^ u]*target[x ^ v]*target[x ^ u ^ v]
              for x, u, v in product(points, range(8), range(0, 64, 8)))
    assert 0 < box < 4096
    count = 0
    for extra in product(range(2), repeat=len(ops)):
        colour = (0, 0, 0, 1, 1, 1) + extra
        boundary = {j for i, pair in enumerate(ops, start=n)
                    for j in pair if colour[i] != colour[j]} | {len(colour)-1}
        records = defaultdict(list)
        for x in points:
            records[tuple(vals[x][j] for j in sorted(boundary))].append(x)
        ent = 0
        for cell in records.values():
            left, right = {x & 7 for x in cell}, {x & 56 for x in cell}
            assert set(cell) == {x | y for x in left for y in right}
            contribution = sum(target[x] for x in cell)
            assert 4096 * contribution**4 <= 64**4 * box
            ent += len(cell) / 64 * log2(64 / len(cell))
            count += 1
        corr = abs(sum(target[x]*(-1)**vals[x][-1] for x in points))/64
        b = -log2(box/4096)/4
        assert ent + 1e-12 >= b*(corr-2**(-b))
    return count


def test_block_variance():
    # Exhaust all colourings rather than sample the missed positions.
    rng = Random(501209)
    checks = 0
    for q in (2, 3, 4):
        for _ in range(30):
            blocks = [[rng.randrange(11) for _ in range(rng.randint(1, 5))] for _ in range(5)]
            total = sum(map(len, blocks))
            largest = max(map(len, blocks))
            missed = [11 - len({x for block, c in zip(blocks, pattern) if c == 0 for x in block})
                      for pattern in product(range(q), repeat=len(blocks))]
            a, b, num = sum(missed), sum(y*y for y in missed), len(missed)
            assert 11 * (num*b-a*a) <= num*a*(11+largest*total)
            checks += num
    return checks

def test_hosts():
    e = tuple(range(5))

    def compose(*args):
        return reduce(lambda p, q: tuple(p[i] for i in q), args, e)

    def cycle(*letters):
        p = list(e)
        for i, j in zip(letters, letters[1:] + letters[:1]):
            p[i] = j
        return tuple(p)

    def inv(p):
        return tuple(p.index(i) for i in e)

    group = [p for p in permutations(e)
             if sum(p[i] > p[j] for i, j in combinations(e, 2)) % 2 == 0]
    a, c = cycle(2, 3, 4), cycle(0, 1, 2)
    alpha = cycle(0, 1, 2, 3, 4)
    guard = compose(cycle(0, 1), cycle(2, 3))
    y = compose(cycle(1, 2), cycle(3, 4))
    yes = compose(cycle(1, 3), cycle(2, 4))
    enc = (e, a)

    def commute(v, g):
        return compose(v, g) == compose(g, v)

    def conjugators(h):
        return {compose(inv(p), h, p): p for p in group}

    conv, conv_guard = conjugators(a), conjugators(guard)
    assert [v for v in group if commute(v, c) and commute(v, alpha)] == [e]
    assert {v for v in group if commute(v, a) and compose(a, v) in conv} == set(enc)
    assert {compose(b, u) for b in conv_guard for u in conv} == set(group)-{e}

    def witnesses(x1, x2, x3, k):
        p1 = compose(inv(c), inv(x2))
        t = compose(c, x2, c)
        s = compose(inv(t), inv(x1), k)
        for delta, p2 in conv.items():
            b = compose(delta, x3)
            p3 = conv_guard.get(compose(s, inv(b)))
            if p3 is not None:
                return p1, e, t, s, p2, inv(compose(p2, x3)), b, p3, inv(compose(p3, b))
        return None

    clauses = {bits: compose(enc[bits[0]], c, enc[bits[1]], c, enc[bits[2]])
               for bits in product(range(2), repeat=3)}
    cases = 0
    for bits, pattern in product(clauses, repeat=2):
        t = witnesses(*(enc[i] for i in bits), clauses[pattern])
        assert (t is None) == (bits == pattern)
        cases += 1

    # For F4, the constant coefficient of inversion is x0 XOR x1.
    # This toy verifier uses that identity directly. Build and check every
    # row of a single common regular host on all four projected inputs.
    graphs = []
    outputs = []
    lifted = 0
    for x in range(4):
        values, lines = [], []

        def var(g):
            values.append(g)
            return len(values)-1

        def line(i, j, k, rhs=e):
            assert len({i, j, k}) == 3
            assert compose(values[i], values[j], values[k]) == rhs
            lines.append(((i, j, k), rhs))

        def central(i, g):
            v = values[i]
            j = var(compose(g, v))
            u, w, t, z = [var(b) for b in (inv(v), e, inv(v), e)]
            line(i, u, w)
            line(j, u, w, g)
            line(t, z, i)
            line(t, z, j, g)
            return j

        identity = var(e)
        central(identity, c)
        central(identity, alpha)

        def pin(i):
            p, q = var(e), var(e)
            line(identity, p, q)
            line(i, p, q, values[i])

        def bit(value):
            i = var(enc[value])
            j = central(i, a)
            p = var(conv[values[j]])
            q = var(inv(values[p]))
            line(p, identity, q)
            line(p, j, q, a)
            return i

        target = inverse(x, basis_modulus(2)) & 1
        assert target == ((x & 1) ^ (x >> 1))
        first, second, result = bit(x & 1), bit(x >> 1), bit(target)
        pin(first)
        pin(second)
        for (u, v, w), k in clauses.items():
            if u ^ v == w:
                continue
            aux = witnesses(values[first], values[second], values[result], k)
            p1, q1, t, s, p2, q2, b, p3, q3 = [var(g) for g in aux]
            line(p1, q1, second, inv(c))
            line(t, p1, q1, c)
            line(first, t, s, k)
            line(p2, result, q2)
            line(p2, b, q2, a)
            line(p3, b, q3)
            line(p3, s, q3, guard)
        y_id = var(y)
        pin(y_id)
        r = var(inv(compose(y, values[result])))
        line(r, y_id, result)
        line(r, result, y_id, yes if target else e)
        root = len(lines)-1
        assert len(lines) == 62

        groups = defaultdict(list)
        before = len(lines)
        copied, new = [], []
        for j in range(4):
            for i, (triple, rhs) in enumerate(lines):
                if i == root and j:
                    triple, rhs = lines[root-1]
                row = []
                for v in triple:
                    occ = len(copied)
                    copied.append(values[v])
                    groups[v].append(occ)
                    row.append(occ)
                new.append((tuple(row), rhs))
        for v, occ in groups.items():
            linked = {occ[0]}
            blocks = []
            for offset in range(3):
                for i in range(0, len(occ), 4):
                    block = [occ[(i+offset+l) % len(occ)] for l in range(4)]
                    blocks.append(set(block))
                    j = len(copied)
                    copied.extend([e, inv(values[v])])
                    new.extend(((entry, j, j+1), e) for entry in block)
            for _ in occ:
                for block in blocks:
                    if linked & block:
                        linked.update(block)
            assert linked == set(occ)
        assert len(new) == 40*before and len(copied) == 30*before
        assert len({frozenset(row) for row, _ in new}) == len(new)
        assert set(Counter(i for row, _ in new for i in row).values()) == {4}
        for row, rhs in new:
            assert len(set(row)) == 3
            assert compose(*(copied[i] for i in row)) == rhs
            lifted += 1
        graphs.append([row for row, _ in new])
        outputs.append([rhs for _, rhs in new])
    assert all(graph == graphs[0] for graph in graphs)
    varying = []
    for pos, column in enumerate(zip(*outputs)):
        if pos == root or len(set(column)) == 1:
            continue
        assert column in ((e, a, e, a), (e, e, a, a))
        varying.append(pos)
    assert len(varying) == 8
    return cases, len(new), lifted

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Nonzero shift masks and face lists", test_shifted_tables())
    print("Field verifier checks", test_verifier())
    print("Circuit outputs after cutting", test_formula_cut())
    print("Crossing records", test_cut_records())
    print("Block colourings", test_block_variance())
    print("Clause cases, host rows and checked row values", test_hosts())
