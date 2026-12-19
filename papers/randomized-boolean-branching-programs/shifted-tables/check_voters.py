"""Finite checks for One voter, a list of voters and derandomization.

Use Python 3.10+ with assertions enabled in the shifted-tables directory.
The small fields test identities, independently of the asymptotic budgets.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt

from check_square import mul, cube, trace, fwht


def bits(x, positions):
    return sum(((x >> i) & 1) << j for j, i in enumerate(positions))


def restricted_prefix():
    # Exhaust every seed in a design with nonempty overlaps.
    design = [(0, 1, 2, 3), (0, 4, 5, 6), (1, 4, 7, 8), (2, 5, 7, 9)]
    tables = [0x439E, 0x7B29, 0x0CDE, 0x0B65]
    checked = 0
    for i, current in enumerate(design):
        for j, earlier in enumerate(design[:i]):
            overlap = sorted(set(current) & set(earlier))
            assert len(overlap) == 1
            keep = [current.index(k) for k in overlap]
            for a in range(1024):
                if bits(a, current):
                    continue
                restricted = []
                for value in range(2):
                    seed = a | (value << overlap[0])
                    restricted.append(tables[j] >> bits(seed, earlier) & 1)
                for z in range(16):
                    seed = a | sum((z >> r & 1) << h for r, h in enumerate(current))
                    assert restricted[bits(z, keep)] == tables[j] >> bits(seed, earlier) & 1
                    checked += 1
    print(f"Restricted prefixes: {checked:,} lookups, including nonempty overlaps.")


def affine_samples(mod, width):
    q = 1 << (mod.bit_length() - 1)
    assert width <= q
    samples = [tuple(a ^ mul(b, j, mod) for j in range(width))
               for a, b in product(range(q), repeat=2)]
    for i, j in combinations(range(width), 2):
        assert len({(row[i], row[j]) for row in samples}) == q*q
    return samples


def shared_checks():
    # An error set is missed iff all sampled points lie in its complement.
    q, width = 16, 8
    rows = affine_samples(19, width)
    masks = Counter(sum(1 << x for x in set(row)) for row in rows)
    assert sum(masks.values()) == q*q
    misses = [0] * (1 << q)
    for mask, count in masks.items():
        misses[mask] = count
    # Subset sums count sample masks contained in each possible good set.
    for i in range(q):
        bit = 1 << i
        for mask in range(1 << q):
            if mask & bit:
                misses[mask] += misses[mask ^ bit]
    for good, count in enumerate(misses):
        err = q - good.bit_count()
        assert count*width*err <= q**3
    # Conditional failure can be one. The bound is needed before conditioning.
    prev = sum(1 << p for p in rows[13])
    assert prev.bit_count() == width
    passed = [r for r in rows if all(prev >> p & 1 for p in r)]
    assert 0 < len(passed) < len(rows)
    assert misses[prev] == len(passed)
    assert len(passed) == misses[prev] and len(passed) * width * (q-width) <= q**3
    # Check every pair of prefix and next-slice good sets in a smaller field.
    small = affine_samples(11, 5)
    pass_bits = [sum(1 << j for j, row in enumerate(small)
                     if all(mask >> p & 1 for p in row)) for mask in range(256)]
    for a, b in product(range(256), repeat=2):
        both = (pass_bits[a] & pass_bits[b]).bit_count()
        assert both == pass_bits[a & b].bit_count()
        assert both * 5 * (8 - b.bit_count()) <= 8**3
    print(f"Shared points: {len(misses):,} error sets and {len(pass_bits)**2:,} pairs of slices.")


def scores():
    q, width = 8, 7
    rows = affine_samples(11, width)
    tests = 0
    for score in product((-1, 0, 1), repeat=q):
        totals = [sum(score[i] for i in r) for r in rows]
        moment = sum(score)
        active = sum(x*x for x in score)
        assert sum(totals) == width * q * moment
        assert sum(x*x for x in totals) == (width*q*active +
                                           width*(width-1)*moment**2)
        if moment > 0:
            failed = sum(x <= 0 for x in totals)
            assert failed*width*moment**2 <= len(rows)*active*q
        tests += 1
    correct = F(99, 100) * (F(99, 100) - F(1, 256))
    assert correct > F(976, 1000)
    assert 2*correct - 1 > F(95, 100)
    assert 1 / (100 * F(95, 100)**2) < F(2, 100)
    print(f"Trial scores: {tests:,} functions, exact first and second moments.")


def dot(a, b):
    return (a & b).bit_count() & 1


def mat(rows, vector):
    return sum(dot(r, vector) << j for j, r in enumerate(rows))


def independent(rows):
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
        else:
            return False
    return True


def kernel_and_lift(rows, width):
    # Small, deliberately exhaustive implementation, independent of elimination.
    kernel = []
    lift = None
    for z in range(1 << width):
        out = mat(rows, z)
        if not out and independent(kernel + [z]):
            kernel.append(z)
        if out == 1 << (len(rows)-1):
            lift = z
    assert len(kernel) == width - len(rows) and lift is not None
    return kernel, lift


def distances():
    # Use x and x^3 over F4. The label of x^3 is the high bit.
    def code(v, w):
        half = sum(trace(mul(v, x, 7) ^ mul(w*2, cube(x, 7), 7), 7) << x
                   for x in range(4))
        return v | (half << 2) | (half << 6)
    d1 = min(code(v, 0).bit_count() for v in range(1, 4))
    d2 = min(code(v, w).bit_count() for v in range(4) for w in range(2) if v or w)
    assert (d1, d2) == (5, 3)
    print(f"Two distances: {d1} and {d2} at t=4, b=10.")
    return [code(1, 0), code(2, 0), code(0, 1)]

def ranks_and_decoding(rows):
    t, b, groups = 4, 10, 4
    kernel, lift = kernel_and_lift(rows, b)
    # First two master bits are v, third bit is the common z.
    # Group zero uses the zero map. The remaining groups use the other maps.
    rank_tests = decode_tests = 0
    for n in (1, 2):
        h = 2 - n
        addresses = []
        cursor = 3
        for group in range(groups):
            offsets = (group & h) << n
            base = cursor
            cursor += len(kernel)
            signal = []
            input_coords = []
            for j in range(b):
                mask = sum(((column >> j) & 1) << (base+k)
                           for k, column in enumerate(kernel))
                if lift >> j & 1:
                    mask ^= group | 4
                signal.append(mask)
                coord = j if j < n else 0
                input_coords.append(1 << coord)
                address = []
                for i in range(n):
                    if i == coord:
                        address.append(mask)
                    else:
                        address.append(1 << cursor)
                        cursor += 1
                addresses.append(address)
            for x, v, z, s in product(range(1 << n), range(4), range(2),
                                      range(1 << len(kernel))):
                seed = v | (z << 2) | (s << base)
                word = mat(input_coords, x) ^ offsets ^ mat(signal, seed)
                decoded = mat(rows, word)
                assert decoded & ((1 << n)-1) == x
                if h:
                    assert (decoded >> n & 1) ^ (x & 1) == group & 1
                assert decoded >> 2 == dot(group, v) ^ z
                decode_tests += 1
        for picked in combinations(addresses, t):
            assert independent(value for cell in picked for value in cell)
            rank_tests += 1
        # Removing z from the zero map exposes the short relation.
        zero = [[x & ~4 for x in cell] for cell in addresses[:b]]
        assert any(not independent(x for cell in picked for x in cell)
                   for picked in combinations(zero, t))
    assert rank_tests == 2*comb(groups*b, t)
    print(f"Global rank: {rank_tests:,} stacks, {decode_tests:,} decodings, "
          "and rank loss without the offset.")


def witnesses():
    # Project all F16 multiples onto two coordinates. For each nonzero v the
    # maps enumerate the uniform output. The exceptional v=0 tests the offset.
    maps = [[mul(i, v, 19) & 3 for i in range(16)] for v in range(16)]
    assert all(Counter(row) == Counter({j: 4 for j in range(4)})
               for row in maps[1:])
    assert isqrt(4+2) == 2
    checks = boundary = 0
    # Two components, four private tapes and four possible two-bit words.
    for words in product(range(4), repeat=8):
        top = Counter(words)
        if max(top.values())*5 < 4*len(words):
            continue
        y = max(top, key=top.get)
        bad = []
        for z in range(4):
            for v, images in enumerate(maps):
                votes = [words[4*i+(w ^ z)] for i in range(2) for w in images]
                if any(5*sum((x ^ y) >> j & 1 for x in votes) >= 2*len(votes)
                       for j in range(2)):
                    bad.append((v, z))
        assert all(v == 0 for v, z in bad)
        assert len(bad) < 1 << isqrt(6)
        checks += 1
        boundary += bool(bad)
    assert boundary
    print(f"Witness counts: {checks} mixtures, {boundary} with exceptional seeds.")


def representatives():
    # Use two possible words. Check the implication for every member, including
    # those inside the promise gap of the agreement test.
    tests = 0
    for counts in product(range(21), repeat=4):
        total = sum(counts)
        if total < 76:
            continue
        collision = [F(k*total + (20-k)*(80-total), 20*80) for k in counts]
        assert max(collision) > F(90, 100)
        assert all(k >= 16 for k, c in zip(counts, collision) if c >= F(86, 100))
        tests += 1
    print(f"Representatives: {tests} dominant lists with exact collision probabilities.")


def three_choices():
    # The first Walsh bit is fixed to one. The next two bits give four
    # children, of which the three-label query keeps the first three.
    signs = {p: [1 - 2*dot(p, x) for x in range(8)] for p in (1, 3, 5, 7)}
    hyperplanes = {a: [x for x in range(16) if not dot(a, x)]
                   for a in range(1, 16, 2)}
    strong = identities = 0
    for table in range(1 << 16):
        c = [(table >> i) & 1 for i in range(16)]
        coefs = fwht(c)
        parent = sum(y*y for y in coefs[1::2])
        energies = []
        for p, sign in signs.items():
            # Multiply the expected shared-tail product by 16^2.
            raw = 2*sum(sum(sign[v] * c[z+v] for v in range(8))**2 for z in (0, 8))
            assert raw == coefs[p]**2 + coefs[p+8]**2
            energies.append(raw)
            identities += 1
        assert sum(energies) == parent
        for a, xs in hyperplanes.items():
            assert 2*sum(c[x] for x in xs) - sum(c) == coefs[a]
        kept = energies[:3]
        if 4*max(kept) > 3*parent:
            strong += 1
            high, second, _ = sorted(kept, reverse=True)
            assert 2*(high-second) > parent
            assert all(4*e <= 3*parent for e in kept if e != high)
    assert strong
    print(f"Three labels: {1<<16:,} truth tables, {identities:,} prefix identities, "
          f"{strong:,} dominant retained children.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    restricted_prefix()
    shared_checks()
    scores()
    ranks_and_decoding(distances())
    witnesses()
    representatives()
    three_choices()
