"""Exact finite checks for windows.tex. Small examples do not prove BV or BW."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def dot(x, y):
    return (x & y).bit_count() & 1


def bits(x, n):
    return [j for j in range(n) if (x >> j) & 1]


def rank(words):
    basis = {}
    for w in words:
        while w:
            j = w.bit_length()
            if j not in basis:
                basis[j] = w
                break
            w ^= basis[j]
    return len(basis)


def gf_mul(x, y, degree=4, modulus=0b10011):
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x >> degree:
            x ^= modulus
    return out


def selector():
    # Conditional expectations for a 4 by 14 matrix on ten free positions.
    columns = range(16)
    events = [frozenset(x for x in columns if not dot(x, u) and not dot(x, v))
              for u, v in combinations(range(1, 16), 2)]
    events = list(dict.fromkeys(events))

    def cost(prefix):
        remaining = 14 - len(prefix)
        return sum(comb(remaining, j) * 3 ** (remaining - j)
                   for event in events
                   for j in range(max(0, 10 - sum(x in event for x in prefix)),
                                  remaining + 1))

    prefix = []
    assert cost(prefix) < 4 ** 14
    for _ in range(14):
        values = [cost(prefix + [x]) for x in columns]
        assert sum(values) == 4 * cost(prefix)
        prefix.append(values.index(min(values)))
    assert not cost(prefix)
    tests = 0
    for subset in combinations(prefix, 10):
        assert rank(subset) >= 3
        tests += 1

    # Truncate a product over F_16 to two bits on every affine hyperplane.
    labels = [gf_mul(x & 15, x >> 4) & 3 for x in range(256)]
    bias = 0
    for u in range(1, 256):
        for v in range(2):
            hist = Counter(labels[x] for x in range(256) if dot(u, x) == v)
            for y in range(4):
                assert abs(hist[y] - 32) <= 128 * 2 / 16
                bias += 1
    print(f"Selector: {tests} restricted ranks, {bias} product counts")


def moves(j):
    x, y = divmod(j, 4)
    for sign, offset in product((-1, 1), range(2)):
        yield ((x + sign * (2 * y + offset)) % 4) * 4 + y
        yield x * 4 + ((y + sign * (2 * x + offset)) % 4)


def sample_rows():
    neighbours = [tuple(moves(j)) for j in range(16)]
    for action in zip(*neighbours):
        assert sorted(action) == list(range(16))
    for mask in range(1, 65535):
        count = sum((mask >> j) & 1 for i in bits(65535 ^ mask, 16)
                    for j in neighbours[i])
        size = mask.bit_count()
        assert 8 * count >= min(size, 16 - size)
    # First and second moments including the zero multiplier fallback.
    permutations = [[gf_mul(a or 1, col, 3, 0b1011) ^ b for col in range(8)]
                    for a, b in product(range(8), repeat=2)]
    tested = 0
    for free in range(256):
        for length in range(1, 9):
            counts = [sum(row[j] < length for j in bits(free, 8))
                      for row in permutations]
            mean = Fraction(length * free.bit_count(), 8)
            assert sum(counts) == 64 * mean
            assert sum(c * c for c in counts) <= 64 * (2 * length + mean**2)
            tested += 1
    print(f"Rows: 65534 directed cuts, {tested} interval moments")


def supports(primary, secondary, radius):
    n = len(primary)
    return [sum(1 << x for x in set(secondary[j]).union(
                *(primary[(j - u) % n] for u in range(radius + 1))))
            for j in range(n)]


def schedule():
    # Two positions per bucket. Use a second address for one member of
    # every other bucket. Compare the cyclic buffer to the defining sets.
    n = 8
    primary = [[i, i + n] for i in range(n)]
    secondary = [[(j + 3) % n] if j % 2 == 0 else [] for j in range(n)]
    unions = 0
    for radius in (1, 2, 3):
        needed = supports(primary, secondary, radius)
        loaded = {}
        probes = []
        for j in list(range(n - radius, n)) + list(range(n)):
            if j not in loaded:
                loaded[j] = primary[j]
                probes.extend(primary[j])
            if len(probes) <= 2 * radius:
                continue
            probes.extend(secondary[j])
            seen = set(secondary[j])
            for u in range(radius + 1):
                seen.update(loaded[(j - u) % n])
            assert seen == set(bits(needed[j], 16))
            if j >= radius and j - radius < n - radius:
                del loaded[j - radius]
        assert len(probes) == 20 and max(Counter(probes).values()) == 2
        for mask in range(1, 255):
            chosen = bits(mask, n)
            runs = sum(not (mask >> ((j - 1) % n)) & 1 for j in chosen)
            expanded = {(j - u) % n for j in chosen for u in range(radius + 1)}
            if len(expanded) < n:
                assert len(expanded) - len(chosen) >= max(runs, radius)
            local = set().union(*(set(primary[j]) for j in expanded))
            extra = set().union(*(set(secondary[j]) for j in chosen))
            support = set().union(*(set(bits(needed[j], 16)) for j in chosen))
            assert support == local | extra
            assert 2 * (len(support) - 2 * len(chosen)) >= (
                len(local) - 2 * len(chosen) + len(extra - {x for j in chosen
                                                            for x in primary[j]}))
            unions += 1
    print(f"Schedules: 3 cyclic buffers, {unions} block unions")

def toeplitz(n, m, seed):
    return [(seed >> j) & ((1 << n) - 1) for j in range(m)]


def linear(rows, x):
    return sum(dot(r, x) << j for j, r in enumerate(rows))


def row_map(left, right):
    rows = []
    for order, seed in [([0, 1, 2, 0], left), ([2, 3, 4, 5], right)]:
        for local in toeplitz(4, 2, seed):
            row = 0
            for j in bits(local, 4):
                row ^= 1 << order[j]
            rows.append(row)
    return rows


def collisions():
    # A repeated address and shared bits across two 2-bit output blocks.
    supports_ = [0b000111, 0b111100]
    masks = [0, supports_[0], supports_[1], 63]
    missed = [2 * sum(not (x & u) for u in supports_) for x in range(64)]
    matrices = [row_map(a, b) for a, b in product(range(32), repeat=2)]
    actual = [[linear(B, x) for x in range(64)] for B in matrices]
    for v in range(1, 64):
        assert sum(row[v] == 0 for row in actual) == 64 * 2 ** missed[v]
    tests = 0
    for free in range(1, 64):
        for parity in range(64):
            space = [x for x in range(64) if (x & free) == x and not dot(x, parity)]
            lhs = sum(2 ** missed[x] - 1 for x in space if x)
            exact = upper = 0
            for j, u in enumerate(masks[1:], 1):
                if u & free == free:
                    continue
                exact += 3 ** j.bit_count() * sum(not (x & u) for x in space if x)
                upper += 4 ** j.bit_count() * 2 ** (free & ~u).bit_count()
            assert exact == lhs <= upper
            tests += 1

    # An arbitrary subset of one nonlinear part and all 16 offsets.
    subset = [x for x in range(64) if not ((x & 1) and (x & 2)) and
              (dot(x, 19) if x & 8 else not dot(x, 37))]
    counts = [Counter(row[x] for x in subset) for row in actual]
    samples = [hist[c] for hist in counts for c in range(16)]
    mean = Fraction(sum(samples), len(samples))
    assert mean == Fraction(len(subset), 16)
    variance = Fraction(sum(y*y for y in samples), len(samples)) - mean**2
    exact = mean * Fraction(15, 16) + Fraction(sum(
        2 ** missed[x ^ y] - 1 for x in subset for y in subset if x != y), 256)
    assert exact == variance

    pairs = 0
    for z, other in combinations(range(8), 2):
        pairs_out = Counter()
        for seed in range(64):
            L = toeplitz(3, 4, seed)
            for c in range(16):
                pairs_out[linear(L, z) ^ c, linear(L, other) ^ c] += 1
        assert len(pairs_out) == 256 and set(pairs_out.values()) == {4}
        pairs += len(pairs_out)
    print(f"Collisions: {tests} restricted sums, {len(samples)} hit counts, "
          f"variance {variance}, {pairs} joint offset counts")

    # Complete the raw selector and the chosen rows to a bijection.
    G = [0b000011, 0b001100]
    repaired = 0
    for B in matrices:
        if rank(G + B) < 6:
            repaired += 1
            B = []
            for j in (4, 5, 0, 1, 2, 3):
                if rank(G + B + [1 << j]) > len(G) + len(B):
                    B.append(1 << j)
        outputs = {(linear(G, x), linear(B, x) ^ linear(G, x)) for x in range(64)}
        assert len(outputs) == 64
    assert 0 < repaired < len(matrices)
    print(f"Balance: {len(matrices)} permutations, {repaired} rank repairs")


def toy_writer():
    # Scaled example with small lists, independent of asymptotic constants.
    # A two-bit product gives group i and layout z. The public choice only
    # affects the affine coefficients. One group deliberately needs repair.
    G = [1 | 16, 2 | 32, 4 | 16, 8 | 32]
    maps = {}
    schedules = {}
    for z in range(2):
        primary = [[(j + z) % 4, (j + z) % 4 + 4] for j in range(4)]
        secondary = [[], [primary[3][0]], [], []]
        order = primary[3] + primary[0] + primary[1] + secondary[1] + primary[2]
        schedules[z] = order
        for i in range(2):
            rows = []
            for j in range(3):
                addresses = primary[j - 1] + primary[j] + secondary[j]
                row = 0
                for pos, index in enumerate(addresses):
                    if ((27 + 3*j + 2*i) >> pos) & 1:
                        row ^= 1 << index
                rows.append(row if i or z else 0)
            if rank(G + rows) < 7:
                rows = []
                for index in order:
                    if rank(G + rows + [1 << index]) > len(G) + len(rows):
                        rows.append(1 << index)
                        if len(rows) == 3:
                            break
            extra = next(1 << j for j in range(8)
                         if rank(G + rows + [1 << j]) == 8)
            maps[i, z] = rows, extra
    images = set()
    fibres = [[] for _ in range(8)]
    for x in range(256):
        sig = linear(G, x & 63)
        i, z = divmod(gf_mul(sig & 3, sig >> 2, 2, 7), 2)
        probes = list(range(6)) + schedules[z]
        assert len(probes) == 15 and max(Counter(probes).values()) <= 3
        rows, extra = maps[i, z]
        y = linear(rows, x) ^ (5 * i) ^ (2 * z)
        images.add((sig, y, dot(extra, x)))
        fibres[y].append(x)
    assert len(images) == 256 and all(len(f) == 32 for f in fibres)

    def gain(fibre, unprobed, depth):
        # Best real minus ideal acceptance, scaled by the fibre size.
        if depth == 4:
            return max(0, len(fibre) - 2)
        return max(sum(gain([x for x in fibre if (x >> j) & 1 == bit],
                            unprobed - {j}, depth + 1) for bit in (0, 1))
                   for j in unprobed)

    gaps = []
    for fibre in fibres:
        g = gain(fibre, set(range(8)), 0)
        # Replacing every depth-two continuation by an independent upper
        # bound on its contribution must dominate the exact adaptive gap.
        worst = max(gain([x for x in fibre if x & mask == a], set(bits(255 ^ mask, 8)), 2)
                    for mask in range(256) if mask.bit_count() == 2
                    for a in range(256) if a & mask == a)
        assert 0 <= g <= 4 * worst
        gaps.append(Fraction(g, 32))
    print(f"Toy writer: {len(images)} distinct images, {len(gaps)} conditional trees, "
          f"worst conditional advantage {max(gaps)}")


def hidden_tail():
    tests = 0
    for n in range(4, 13):
        for k in range(1, n):
            free_sets = [sum(1 << j for j in c) for c in combinations(range(n), k)]
            # Two disjoint sets of new positions, with dummy trials allowed.
            length = n // 2
            for l in range(1, length + 1):
                for cap in range(l):
                    fail = 0
                    left = (1 << l) - 1
                    right = left << length
                    for mask in free_sets:
                        fail += ((mask & left).bit_count() > cap and
                                 (mask & right).bit_count() > cap)
                    mass = Fraction(comb(length, cap) * k**cap * (n-k)**(length-cap),
                                    n**length)
                    conditioned = Fraction(fail, len(free_sets))
                    assert conditioned <= (n + 1) * (1 - mass)**2
                    tests += 1
    print(f"Lower tail: {tests} fixed-size conditioning bounds")


if __name__ == "__main__":
    selector()
    sample_rows()
    schedule()
    collisions()
    toy_writer()
    hidden_tail()
