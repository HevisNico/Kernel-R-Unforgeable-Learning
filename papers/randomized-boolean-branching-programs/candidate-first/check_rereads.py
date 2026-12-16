"""Exact finite checks for The price of reading an input again (standard library)."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def masks(n, size):
    for positions in combinations(range(n), size):
        yield sum(1 << i for i in positions)


def segments():
    """Branch on replies, revisit bits, and stop at different output lengths."""
    n = 6
    tests = revisiting = 0
    for start in range(6):
        for hidden in masks(n, 3):
            values = defaultdict(set)
            ends = defaultdict(set)
            for x in range(1 << n):
                observed = x & ~hidden
                state = start
                out = ()
                seen = 0
                for t in range(6):
                    j = (state + (t // 2)) % n
                    revisiting += bool(seen >> j & 1)
                    seen |= 1 << j
                    answer = x >> j & 1
                    state = (state + 3 * answer + t % 2) % n
                    out += (answer ^ (state & 1),)
                    cost = (seen & hidden).bit_count()
                    for q in range(cost, 4):
                        values[observed, len(out), q].add(out)
                    if len(out) >= 3 and state == 0:
                        break
                for q in range(cost, 4):
                    ends[observed, q].add(out)
            for key, strings in list(values.items()) + list(ends.items()):
                assert len(strings) <= 1 << key[-1]
                tests += 1
    print(f"Output lists: {tests}, simulated repeat probes: {revisiting}")


def block_events():
    """Compare independent and fixed-size sampling on overlapping blocks."""
    n = 12
    all_masks = tuple(range(1 << n))
    tests = successes = 0
    for shift in range(2, 6):
        blocks = [sum(1 << ((j + i * shift) % n) for j in range(5)) for i in range(3)]
        seen = 0
        parts = []
        for block in blocks:
            parts.append(block & ~seen)
            seen |= block
        assert sum(p.bit_count() for p in parts) == seen.bit_count()
        for cutoff in (1, 2, 3, 4):
            # For each fresh part allow room for all its removed coordinates.
            targets = [cutoff - (block ^ part).bit_count() for block, part in zip(blocks, parts)]
            independent = F(1)
            for part, t in zip(parts, targets):
                size = part.bit_count()
                independent *= 1 - F(sum(comb(size, j) for j in range(t + 1)), 1 << size)
            misses = fixed_misses = 0
            for hidden in all_masks:
                good = any((hidden & part).bit_count() <= t for part, t in zip(parts, targets))
                if good:
                    assert any((hidden & block).bit_count() <= cutoff for block in blocks)
                misses += not good
                fixed_misses += not good and hidden.bit_count() == n // 2
                tests += 1
                successes += good
            assert F(misses, 1 << n) == independent
            assert F(fixed_misses, comb(n, n // 2)) <= (n + 1) * independent
    print(f"Block samples: {tests}, simultaneous tests finding a short list: {successes}")


def mul(a, b, mod):
    lead = 1 << (mod.bit_length() - 1)
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & lead:
            a ^= mod
    return result


def direct(poly, x, mod):
    y = 0
    for c in reversed(poly):
        y = mul(y, x, mod) ^ c
    return y


def arithmetic():
    # k=4, ell=2, |B|=6. Field moduli are Z^6+Z^3+1 and Z^7+Z+1.
    large, small = 0b1001001, 0b10000011
    for modulus, N in ((large, 64), (small, 128)):
        for x in range(1, N):
            assert len({mul(x, y, modulus) for y in range(N)}) == N
    table = [[mul(i, j, small) for j in range(128)] for i in range(128)]
    # For each field point, weights for all six bits packed into a list.
    weights, powers = [], []
    for z in range(128):
        p = [1]
        for j in range(127):
            p.append(table[p[-1]][z])
        powers.append(p)
        w = [0] * 6
        for i in range(81):
            residue = i % 9
            bits = 1 << residue if residue < 6 else 9 << (residue - 6)
            coeff = p[127 - i] ^ (i == 0)
            for j in range(6):
                if bits >> j & 1:
                    w[j] ^= coeff
        weights.append(w)
    # Check every monomial before evaluating the composed polynomial.
    rem = 1
    for i in range(81):
        for j in range(6):
            value = 0
            for z in range(128):
                value ^= table[weights[z][j]][powers[z][i]]
            assert value == rem >> j & 1
        rem = mul(rem, 2, large)
    vectors = []
    for z in range(128):
        row = []
        for c in range(64):
            value = 0
            for j in range(6):
                if c >> j & 1:
                    value ^= powers[z][j]
            row.append(value)
        vectors.append(row)
    checks = maps = 0
    for seed in range(16):
        poly = [(31 * i + 13 * i**2 + (seed ^ (7 * i)) * (i + 1)) % 64 for i in range(16)]
        hist = Counter()
        for b in range(64):
            total = [0] * 6
            for z, row in enumerate(vectors):
                val = 0
                for c in reversed(poly):
                    val = table[val][row[b]] ^ row[c]
                for j, weight in enumerate(weights[z]):
                    total[j] ^= table[val][weight]
            assert all(x in (0, 1) for x in total)
            result = sum(x << j for j, x in enumerate(total))
            assert result == direct(poly, b, large)
            checks += 1
            for a in range(4):
                hist[a ^ (result & 3)] += 1
        assert set(hist.values()) == {64} and len(hist) == 4
        maps += 1
    print(f"Field calculations: 81 monomials, {checks} polynomial evaluations, {maps} balanced maps")


def compatibility():
    counts = Counter()
    # Ternary words, with -1 marking an unqueried position.
    words = list(product((-1, 0, 1), repeat=5))
    for a, b in product(words, repeat=2):
        common = [j for j in range(5) if min(a[j], b[j]) >= 0]
        agree = all(a[j] == b[j] for j in common)
        exact = (1 << len(common)) if agree else 0
        expansion = 0
        for t in range(len(common) + 1):
            for subset in combinations(common, t):
                exponent = sum(a[j] + b[j] for j in subset)
                expansion += (-1)**exponent
        assert expansion == exact
        counts[len(common)] += 1
    print(f"Compatibility entries: {sum(counts.values())}, by overlap: {[counts[j] for j in range(6)]}")


def identity_example():
    t = 3
    runs = repeated = accepts = 0
    for a, b, x, z in product(range(1 << t), repeat=4):
        seen = set()
        old = 0
        ok = True
        for phase, selector in enumerate((a, b)):
            for j in range(t):
                side = (selector >> j & 1) ^ phase
                addr = (j, side)
                old += addr in seen
                seen.add(addr)
                if ((x, z)[side] >> j & 1) != phase:
                    ok = False
                    break
            if not ok:
                break
        runs += 1
        repeated += old
        accepts += ok
        assert old <= 1
        if ok:
            assert a == b and not old
    assert accepts == 1 << t
    matrix = []
    for a in range(1 << t):
        p = {(j, a >> j & 1) for j in range(t)}
        row = []
        for b in range(1 << t):
            q = {(j, 1 ^ (b >> j & 1)) for j in range(t)}
            row.append(int(not (q & p)))
        matrix.append(row)
    assert all(v == int(i == j) for i, row in enumerate(matrix) for j, v in enumerate(row))
    print(f"Identity example: {runs} runs, {repeated} with one repeat, {accepts} accepting, rank {len(matrix)}")


def prescribed():
    # A three-bit repeated set followed by one of two ordinary orders on seven bits.
    # Record the first two bits of the chosen order and the matching suffix words.
    hist = Counter()
    grouped = defaultdict(set)
    for x in range(1024):
        z, word = x & 7, x >> 3
        first = word & 1
        j = 1 + (first ^ (z & 1))
        second = word >> j & 1
        P = (1 << j) | 1
        # The state fixes the order and retains the second reply.
        y = ((word >> 3) ^ (z << 1) ^ second) & 15
        hist[y, z] += 1
        grouped[y, z, j, second].add(word & ~P)
    total = sum(hist.values())
    assert total == 1024
    assert F(total, 16 * 8) == 2**(2 + 1)
    assert sum(map(len, grouped.values())) == total
    samples = 0
    for (y, z, j, second), words in grouped.items():
        P = (1 << j) | 1
        for J in masks(7, 2):
            q = J & ~P
            actual = sum(any((x & q) == (w & q) for w in words) for x in range(128))
            assert actual * (1 << q.bit_count()) <= len(words) * 128
            samples += 1
    print(f"Fixed-set verification: {len(grouped)} suffix lists, {samples} projection checks")


if __name__ == "__main__":
    segments()
    block_events()
    arithmetic()
    compatibility()
    identity_example()
    prescribed()
