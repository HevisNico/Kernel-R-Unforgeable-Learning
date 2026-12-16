#!/usr/bin/env python3
"""Finite checks for Disjoint segments and bit prediction.

Use Python 3.10 or later, with assertions enabled. These examples check
identities and small programs. The asymptotic statements require proofs.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, product
from math import comb, prod
from operator import xor
from random import Random


def bit(x, j):
    return (x >> j) & 1


def chi(x):
    return 1 - 2 * (x.bit_count() & 1)


def bits(mask):
    return {i for i in range(mask.bit_length()) if bit(mask, i)}


def mask_of(indices):
    return sum(1 << i for i in indices)


def rank(rows):
    basis = {}
    for value in rows:
        while value:
            j = value.bit_length()
            if j not in basis:
                basis[j] = value
                break
            value ^= basis[j]
    return len(basis)


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for j in range(len(out)):
            if not j & step:
                a, b = out[j], out[j + step]
                out[j], out[j + step] = a + b, a - b
        step *= 2
    return out


def check_rank():
    # Exhaust all subsets of F_2^3, allowing dependent directions.
    points = range(8)
    cases = 0
    for family in range(256):
        d = bits(family)
        coeff = {j: (j+1) * (-1)**j for j in d}
        phase = [sum(a * chi(x & j) for j, a in coeff.items()) for x in points]
        for q in (1, 2, 3):
            hist = Counter()
            for h in product(points, repeat=q):
                alive = [j for j in d if all(chi(j & v) < 0 for v in h)]
                hist[rank(alive)] += 1
                diff = phase[:]
                for v in h:
                    diff = [diff[x] - diff[x ^ v] for x in points]
                assert diff == [(1 << q) * sum(coeff[j] * chi(j & x) for j in alive)
                                for x in points]
                cases += 1
            for s in (1, 2, 3):
                # Clear denominators in the union bound for surviving rank.
                count = sum(value for r, value in hist.items() if r >= s)
                assert count * 2**(q*s) <= (8**q) * comb(len(d), s)
    print(f"Rank and additive differences passed for {cases} pairs of a family and a direction tuple")


def gf_mul(x, y):
    # F_256 in the polynomial basis for X^8 + X^4 + X^3 + X + 1.
    acc = 0
    while y:
        if y & 1:
            acc ^= x
        x <<= 1
        if x & 256:
            x ^= 0x11B
        y >>= 1
    return acc


def gf_inv(x):
    z = 1
    for digit in bin(254)[2:]:
        z = gf_mul(z, z)
        if digit == "1":
            z = gf_mul(z, x)
    return z


def gf_trace(x):
    t = 0
    for _ in range(8):
        t ^= x
        x = gf_mul(x, x)
    assert t in (0, 1)
    return t


def check_inverse():
    xs = range(256)
    signs = [1 - 2 * gf_trace(gf_inv(x)) for x in xs]
    assert sum(signs) == 0
    assert all(gf_mul(x, gf_inv(x)) == (x != 0) for x in xs)
    checked = 0
    for h in ((), (3,), (33,), (1, 2), (7, 11), (31, 23, 45)):
        assert rank(h) == len(h)
        values = signs[:]
        for v in h:
            values = [values[x] * values[x ^ v] for x in xs]
        corr = [sum(values[x] * values[x ^ z] for x in xs) for z in xs]
        assert walsh(corr) == [a*a for a in walsh(values)]
        assert all(abs(a) <= 3 * (2**(len(h)+1)) * 16
                   for z, a in enumerate(corr) if rank((*h, z)) > len(h))
        checked += len(corr)
    print(f"Correlation identities passed for {checked} shifts over F_256")


def check_restriction():
    # The same position may occur several times on one path.
    n, depth = 6, 4
    def address(path):
        return (sum((i+1)*v for i, v in enumerate(path)) + len(path)**2) % n

    def residual(x, live, path=(), known=0, answers=0):
        if len(path) == depth:
            return 0
        j = address(path)
        if not bit(live, j):
            return residual(x, live, path + (bit(x, j),), known, answers)
        if bit(known, j):
            return residual(x, live, path + (bit(answers, j),), known, answers)
        return 1 + max(residual(x, live, path + (a,), known | (1 << j),
                                answers | (a << j)) for a in (0, 1))

    checked = 0
    for x in range(1 << n):
        counts = Counter(residual(x, v) for v in range(1 << n))
        for j in range(1, depth+1):
            # Each mark is independently present with probability 1/2.
            lhs = sum(counts[d] for d in counts if d >= j)
            assert lhs * (1 << j) <= (1 << n) * (1 << (j-1)) * comb(depth, j)
        checked += sum(counts.values())
    print(f"Residual depth checked for {checked} input and mask pairs")


def check_dihedral():
    rng = Random(934960)
    checked = 0
    for modulus in range(2, 10):
        for _ in range(30):
            # After exposure each update depends on at most one bit.
            program = []
            for _step in range(9):
                index = rng.choice([None, 0, 1, 2, 3])
                pair = [(rng.choice((-1, 1)), rng.randrange(modulus)) for _ in range(2)]
                if index is None:
                    pair[1] = pair[0]
                program.append((index, pair))
            for z0 in range(modulus):
                lift = []
                for x in range(16):
                    z = z0
                    data = []
                    for index, pair in program:
                        s, b = pair[0 if index is None else bit(x, index)]
                        assert (b + s) % modulus == (b + (1 if modulus == 2 else s)) % modulus
                        z = (s*z+b) % modulus
                        data.append((s, b))
                    r = z0 * prod(s for s, _ in data)
                    r += sum(b * prod(s2 for s2, _ in data[i+1:])
                             for i, (_, b) in enumerate(data))
                    assert r % modulus == z
                    lift.append(r)
                    checked += 1
                active = sum(idx is not None for idx, _ in program)
                assert sum(a != 0 for a in walsh(lift)) <= 3*active+2
    print(f"Signed affine composition checked on {checked} runs")


def check_rows():
    # The full row difference is zero or plus or minus 2^k.
    cases = 0
    for k in range(1, 7):
        counts = Counter()
        for x, y in product(range(1 << k), repeat=2):
            d = prod(chi(bit(x, j)) - chi(bit(y, j)) for j in range(k))
            counts[d % 3] += 1
            assert bool(d) == (x ^ y == (1 << k) - 1)
            for z0 in range(3):
                z = z0
                for scan in range(2):
                    for j in range(k):
                        if bit(x, j):
                            z = -z
                    if scan == 0:
                        z += 1
                assert z % 3 == (z0 + chi(x)) % 3
            cases += 1
        assert counts[1] == counts[2] == 2**(k-1)
        assert counts[0] == 4**k - 2**k
    # A two-bit selector addresses four rows of two bits each.
    values = [chi((x >> (2 + 2*(x & 3))) & 3) for x in range(1024)]
    assert sum(a != 0 for a in walsh(values)) == 4**2
    for modulus in (2, 3):
        mass = [1]+[0]*(modulus-1)
        for _ in range(10):
            den = sum(mass)
            assert modulus * mass[0] >= den
            if modulus == 2:
                mass = [den, den]
            else:
                mass = [2*mass[i]+mass[(i+1)%3]+mass[(i-1)%3] for i in range(3)]
    print(f"Row checks passed on {cases} pairs, including reflections, walks and selector spectrum")


def run_layers(x):
    """Four segments of three reads. The layer and state determine the address."""
    state = 0
    trace = []
    for i in range(4):
        entry = state
        path = []
        for t in range(3):
            j = (i + state + 2*t) % 6
            answer = bit(x, j)
            state = (state + (t+1) * answer + i + 1) % 4
            path.append((j, answer))
        trace.append((entry, tuple(path), state))
    return trace, (1 if state in (0, 3) else -1)


def check_oblivious():
    """Check all simulator decisions, including those on disconnected parity cells."""
    db = [run_layers(x) for x in range(64)]
    checks = Counter()
    for subset in combinations(range(6), 4):
        vmask = mask_of(subset)
        for mask in (0, 0b110011, 0b101101):
            cells = defaultdict(list)
            for x in range(64):
                cells[x & ~vmask, chi(x & mask)].append(x)
            for group in cells.values():
                nodes = defaultdict(list)
                for x in group:
                    trace, final = db[x]
                    for i, (state, path, exit_state) in enumerate(trace):
                        for t, (j, val) in enumerate(path):
                            nodes[i, state, path[:t]].append((j, val, exit_state, final))
                relevant = [set() for _ in range(4)]
                for (i, state, _), records in nodes.items():
                    pos, val, output, final = map(set, zip(*records))
                    assert len(pos) == 1
                    if min(len(val), len(output), len(final)) > 1:
                        relevant[i].update(pos)
                assert all(row <= set(subset) for row in relevant)
                for cap in (2, 4, 5):
                    light = {j for j in subset if sum(j in row for row in relevant) < cap}
                    if len(light) < 2:
                        continue
                    for live in combinations(sorted(light), 2):
                        free = set(live)
                        reserved = [row & free for row in relevant]
                        assert sum(len(row) == 1 for row in reserved) <= cap * len(live)
                        for x in group:
                            true, answer = db[x]
                            state, result = 0, None
                            for i in range(4):
                                assert state == true[i][0]
                                partial = ()
                                for t in range(3):
                                    pos, val, output, final = map(set, zip(*nodes[i, state, partial]))
                                    j = next(iter(pos))
                                    if len(final) == 1:
                                        result = next(iter(final))
                                        checks["return"] += 1
                                        break
                                    if len(output) == 1:
                                        state = next(iter(output))
                                        checks["skip"] += 1
                                        break
                                    if len(val) == 1:
                                        value = next(iter(val))
                                        checks["forced"] += 1
                                    elif j not in free:
                                        value = bit(x, j)
                                    elif len(reserved[i]) == 1:
                                        assert reserved[i] == {j}
                                        value = bit(x, j)
                                        checks["scheduled"] += 1
                                    else:
                                        result = 0
                                        checks["reject"] += 1
                                        # Rejection must occur on the genuine prefix, with a second
                                        # candidate in this segment even if it is absent from that path.
                                        assert (j, bit(x, j)) == true[i][1][t]
                                        assert len(reserved[i]) >= 2
                                        assert j in reserved[i] and j in {a for a, _ in true[i][1]}
                                        break
                                    partial += ((j, value),)
                                    assert partial == true[i][1][:len(partial)]
                                else:
                                    state = next(record[2] for record in nodes[i, state, partial[:-1]]
                                                 if record[1] == partial[-1][1])
                                if result is not None:
                                    break
                                assert state == true[i][-1]
                            if result is None:
                                result = 1 if state in (0, 3) else -1
                            assert result in (0, answer)
                            checks["total"] += 1
    assert min(checks[key] for key in ("return", "skip", "forced", "scheduled", "reject")) > 0
    print(f"Fixed schedules simulated {checks['total']} paths with "
          f"{checks['reject']} rejections and no wrong answers")


def check_nearby():
    # With at most one distinct free query per path, a nonconstant
    # row must change on flipping the same bit everywhere on the face.
    checked = 0
    for v in range(64):
        for centre in range(64):
            if centre & v:
                continue
            face = [x for x in range(64) if x & ~v == centre]
            for i, p in product(range(4), repeat=2):
                paths, exits = {}, {}
                for x in face:
                    z = p
                    reads = []
                    for t in range(3):
                        j = (i + z + 2*t) % 6
                        if bit(v, j):
                            reads.append(j)
                        z = (z + (t+1)*bit(x, j) + i + 1) % 4
                    paths[x] = reads
                    exits[x] = z
                if max(len(set(row)) for row in paths.values()) <= 1 and len(set(exits.values())) > 1:
                    labels = set().union(*(set(row) for row in paths.values()))
                    assert len(labels) == 1
                    j = labels.pop()
                    assert all(exits[x] != exits[x ^ (1 << j)] for x in face)
                    checked += 1
    print(f"Flip sensitivity verified on {checked} nonconstant univariate rows")


def check_reachable():
    """Enumerate all two-bit faces through fixed inputs for the first rejection bound."""
    n, segments, depth = 32, 5, 2

    def segment(i, state, x):
        j = (6 * i + state) % n
        a = bit(x, j)
        k = (j + 1 + a) % n
        return (state + a + 2 * bit(x, k)) % 4, {j, k}

    def run(x):
        state = 0
        entries = []
        for i in range(segments):
            entries.append(state)
            state, _ = segment(i, state, x)
        return entries

    faces = rejected = other_entries = 0
    for x in (0, (1 << n) - 1, 0x517F2A9B, 0xAAAAAAAA):
        true = run(x)
        failures = 0
        for a, b in combinations(range(n), 2):
            faces += 1
            free = {a, b}
            face = [x, x ^ (1 << a), x ^ (1 << b), x ^ (1 << a) ^ (1 << b)]
            reached = {y: run(y) for y in face}
            for i in range(segments):
                for p in {path[i] for path in reached.values()}:
                    row = {z: segment(i, p, z) for z in face}
                    if any(free <= reads for _, reads in row.values()):
                        # Reject the entire row, including paths that avoid the second bit.
                        reached = {y: path for y, path in reached.items() if path[i] != p}
                        continue
                    if len({exit_state for exit_state, _ in row.values()}) == 1:
                        continue
                    labels = free & set.union(*(reads for _, reads in row.values()))
                    assert len(labels) == 1
                    j = labels.pop()
                    y = next(z for z, path in reached.items() if path[i] == p)
                    assert j in row[y][1]
                    for z in (x, y):
                        assert row[z][0] != row[z ^ (1 << j)][0]
                    other_entries += p != true[i]
            failures += x not in reached
        bound = 2 * Q(2, n) ** 2 * segments * depth**2
        assert 0 < Q(failures, comb(n, 2)) <= bound < 1
        rejected += failures
    assert other_entries > 0
    print(f"Reachability checked on {faces} faces with {rejected} first rejections "
          f"and {other_entries} witnesses from other entry states")


def check_masks():
    """Use two independent masks for each of two adaptive trees."""
    n, u, b = 4, 2, 1
    inputs = range(1 << n)
    masks = tuple(sum(1 << j for j in sub) for sub in combinations(range(n), b))
    pi = Q(comb(u, b), len(masks))

    def tree(x, i):
        a = 2 * i
        j = (a + 1 + bit(x, a)) % n
        accepted = bit(x, j) == i or bit(x, a) == 0
        omitted = ((1 << n) - 1) ^ ((1 << a) | (1 << j))
        return accepted, omitted

    def indicator(x, i, mask):
        ok, omitted = tree(x, i)
        return int(ok and mask & ~omitted == 0)

    def h(x):
        phase = bit(x, 0) * bit(x, 1) + bit(x, 2) * bit(x, 3) + (x == 0)
        return 1 - 2 * (phase & 1)

    corr = Q(sum(h(x) * tree(x, 0)[0] * tree(x, 1)[0] for x in inputs), len(inputs))
    assert corr != 0
    shifted, count = 0, 0
    for x in inputs:
        for a, b1, c, d in product(masks, repeat=4):
            y = x ^ a ^ b1 ^ c ^ d
            value = h(y)
            for i, p, q in ((0, a, b1), (1, c, d)):
                both = indicator(y, i, p) * indicator(y, i, q)
                z = y ^ p ^ q
                assert both == indicator(z, i, p) * indicator(z, i, q)
                value *= both
            shifted += value
            count += 1
    assert Q(shifted, count) == pi ** 4 * corr
    # Group mask pairs by XOR difference, keeping their multiplicities.
    dist = Counter(x ^ y for x, y in product(masks, repeat=2))
    assert max(dist.values()) <= len(masks)
    box = 0
    for directions in product(dist, repeat=4):
        corners = [0]
        for z in directions:
            corners += [a ^ z for a in corners]
        box += prod(dist[z] for z in directions) * sum(
            prod(h(x ^ c) for c in corners) for x in inputs
        )
    rhs = Q(box, len(masks) ** 8 * len(inputs))
    assert (pi ** 4 * corr) ** 16 <= rhs <= 1
    # On six coordinates the four directions can be independent.
    basis = [1 << i for i in range(6)]
    span_counts = Counter({frozenset({0}): 1})
    for _ in range(4):
        new = Counter()
        for span, w in span_counts.items():
            for e in basis:
                for f in basis:
                    z = e ^ f
                    new[span | frozenset(v ^ z for v in span)] += w
        span_counts = new
    assert sum(span_counts.values()) == len(basis) ** 8
    assert 0 < sum(v for s, v in span_counts.items() if len(s) == 16)
    print(f"Translation and repeated squaring checked on {count} cases with correlation {corr}")


def check_rotation():
    n, L = 16, 4
    # Every cyclic interval of length eight spans after adjoining a one.
    columns = [0, 1, 2, 4, 8, 3, 5, 6] * 2
    assert rank([j | n for j in columns[:8]]) == L+1
    possibilities = defaultdict(set)
    conditioned = defaultdict(set)
    for x in range(1 << n):
        r = reduce(xor, (columns[j] for j in bits(x)), 0)
        prefix = 0
        for t in range(n):
            j = (r+t) % n
            new = prefix ^ bit(x, j)
            if t == 7:
                possibilities[j, r, prefix].add((bit(x, j), new, chi(x)))
            conditioned[r, t].add(j)
            prefix = new
        assert (1 - 2*prefix) == chi(x)
    for j in range(n):
        stats = set().union(*(out for (addr, _, _), out in possibilities.items() if addr == j))
        assert {a for a, _, _ in stats} == {0, 1}
        assert any(len({v for _, v, _ in out}) == 2 and len({s for _, _, s in out}) == 2
                   for (addr, _, _), out in possibilities.items() if addr == j)
    assert all(len(addresses) == 1 for addresses in conditioned.values())
    print(f"Rotation checked on {1 << n} inputs and {len(conditioned)} offset and time pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO to enable assertions.")
    check_rank()
    check_inverse()
    check_restriction()
    check_dihedral()
    check_rows()
    check_oblivious()
    check_nearby()
    check_reachable()
    check_rotation()
    check_masks()
    print("All finite checks passed.")
