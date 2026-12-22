"""Finite examples for Rank tests and heavy prefixes. Run with Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def multiply(x, y, modulus):
    """Polynomial bases, with the leading term included in modulus."""
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x.bit_length() == modulus.bit_length():
            x ^= modulus
        y >>= 1
    return result


def pack(values, width):
    return sum(value << (width * i) for i, value in enumerate(values))


def unpack(word, width, count):
    return tuple(word >> (width * i) & ((1 << width) - 1) for i in range(count))


def rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def walsh(counts):
    result = counts.copy()
    step = 1
    while step < len(result):
        for start in range(0, len(result), step * 2):
            for i in range(start, start + step):
                a, b = result[i], result[i + step]
                result[i], result[i + step] = a + b, a - b
        step *= 2
    return result


def product_law():
    """All 3 by 2 matrices over F4, including every frequency of the law."""
    def mul(x, y):
        return multiply(x, y, 0b111)

    counts = [0] * 4096
    for u in product(range(4), repeat=3):
        for v in product(range(4), repeat=2):
            counts[pack([mul(x, y) for x in u for y in v], 2)] += 1
    # Trace dual to 1, Y for Y^2 + Y + 1. Check the pairing directly.
    dual = (0, 3, 1, 2)
    for mask, a in product(range(4), repeat=2):
        c = mul(dual[mask], a)
        assert c ^ mul(c, c) == (a & mask).bit_count() % 2
    spectrum = walsh(counts)
    for mask, coefficient in enumerate(spectrum):
        c = [dual[b] for b in unpack(mask, 2, 6)]
        minors = [mul(c[i], c[j + 1]) ^ mul(c[j], c[i + 1])
                  for i, j in combinations((0, 2, 4), 2)]
        field_rank = 2 if any(minors) else int(any(c))
        assert coefficient * 4**field_rank == 1024
    assert max(map(abs, spectrum[1:])) == 256
    support = {x for x, count in enumerate(counts) if count}
    print(f"F4 products: support {len(support)}, {len(spectrum)} Walsh coefficients, bias 1/4")
    return support


def shared_rows(support):
    """Shorten rows to four bits and also test shared projections to three."""
    def scale(a, row):
        return pack([multiply(a, c, 7) for c in unpack(row, 2, 2)], 2)

    def evaluate(x, a):
        c = unpack(x, 2, 6)
        a2 = multiply(a, a, 7)
        return pack([c[j] ^ multiply(a, c[2 + j], 7)
                     ^ multiply(a2, c[4 + j], 7) for j in (0, 1)], 2)

    # Each pair of addresses shares one seed bit.
    sets = (0b011, 0b110, 0b101)
    addresses = [[pack([y >> j & 1 for j in range(3) if s >> j & 1], 1)
                  for s in sets] for y in range(8)]
    # For each earlier row, reconstruct its address using just the fixing
    # and the bits shared with the current address.
    replay = []
    for y in range(8):
        for i, current in enumerate(sets):
            fixed = y & ~current
            for j in range(i):
                common = current & sets[j]
                assert common.bit_count() == 1
                replay.append((addresses[y][j], addresses[fixed | (y & common)][j]))
    # Dropping the same coordinate on all rows gives four choices of z.
    def drop(row, z):
        return (row & ((1 << z) - 1)) | ((row >> (z + 1)) << z)

    projected = [[drop(row, z) for row in range(16)] for z in range(4)]
    values = []
    cover = []
    misses = 0
    for x in range(4096):
        rows = unpack(x, 4, 3)
        table = tuple(evaluate(x, a) for a in range(4))
        values.append(table)
        assert all(table[a] == table[b] for a, b in replay)
        # W consists of the first two rows. The five lines have
        # representatives (1, 0) and (c, 1) for c in F4.
        a, b, _ = rows
        line_count = int(a == 0) + sum(scale(c, a) == b for c in range(4))
        hit = rank((a, scale(2, a), b)) == 3
        assert hit == (line_count == 0)
        assert line_count in (0, 1, 5)
        cover.append(line_count)
        for indices in addresses:
            for proj in projected:
                if rank(proj[table[a]] for a in indices) == 3:
                    hit = True
        misses += int(not hit)
        if x in support:
            assert not hit
    for points in combinations(range(4), 3):
        assert len({tuple(row[a] for a in points) for row in values}) == 4096
    spectrum = walsh(cover)
    mean = Fraction(spectrum[0], 4096)
    assert mean == Fraction(5, 16)
    assert sum(map(abs, spectrum)) == 5 * 4096
    # The affine rescaling is (8 G + 3) / 11 at these parameters.
    scaled = [8 * value + 3 for value in cover]
    assert all(value >= 11 * int(g > 0) for value, g in zip(scaled, cover))
    coefficients = walsh(scaled)
    assert 2 * coefficients[0] == 11 * 4096
    cost = Fraction(sum(map(abs, coefficients[1:])), 11 * 4096)
    assert cost == (5 - mean) / (2 * (1 - mean))
    print(f"Shared maps: {misses} misses, all 4 interpolation triples injective")
    print(f"Line cover: mean {mean}, total mass 5, cost at mean 1/2 is {cost}")

    # Independent row projections can increase rank. This is a negative control.
    for x in sorted(support):
        for indices in addresses:
            a, b, c = (values[x][j] for j in indices)
            if rank((projected[0][a], projected[1][b], projected[2][c])) == 3:
                print(f"Separate maps: product {x} gives full rank")
                return
    raise AssertionError("Expected failure for separate maps")


def indexed_hybrid():
    """Two overlapping addresses for quadratic polynomials over F4.

    For seed (y,z) compare the XOR of the projected rows with the
    projection of a prescribed word depending on y. The hybrid with
    a uniform second row always has acceptance probability one half.
    """
    def project(z, word):
        return (z & word).bit_count() % 2

    def evaluate(x, a):
        c = unpack(x, 2, 6)
        return pack([c[j] ^ multiply(a, c[2 + j] ^ multiply(a, c[4 + j], 7), 7)
                     for j in (0, 1)], 2)

    # Bits 0 and 1 address the earlier row. Bits 1 and 2 address the
    # current one, so only bit 0 is fixed and only bit 1 is shared.
    records = set()
    bad_triples = {}
    for x in range(4096):
        values = [evaluate(x, a) for a in range(4)]
        for fixed in range(2):
            record = (values[fixed], values[fixed | 2])
            records.add((fixed, record))
            bad = []
            for a in range(4):
                y = fixed | (a << 1)
                target = y ^ (y << 1)
                earlier = record[a & 1]
                assert earlier == values[y & 3]
                # Derive the unique bad current word from the record alone.
                witness = earlier ^ target
                hits = sum((project(z, values[y & 3]) ^ project(z, values[y >> 1]))
                           == project(z, target) for z in range(16))
                assert hits == (16 if witness == values[a] else 8)
                if hits > 8:
                    bad.append((a, witness))
            for triple in combinations(bad, 3):
                # The three address-word pairs alone recover the input.
                assert bad_triples.setdefault(triple, x) == x
    assert len(records) == 512 and bad_triples
    print(f"Indexed test: {len(records)} records, {len(bad_triples)} witness triples")


def outer_code():
    """All bad sets of at most three symbols for Q=16, k=3, H=ell=2."""
    def mul(x, y):
        return multiply(x, y, 0b10011)

    # Y^3 - 2 has no root in F16, hence is irreducible.
    assert all(mul(y, mul(y, y)) != 2 for y in range(16))
    constants = set()
    triples = Counter()
    for a, b, c in product(range(16), repeat=3):
        # f = a + bY + cY^2. The second symbol uses f^2 modulo Y^3 - 2.
        d, e, f = mul(a, a), mul(2, mul(c, c)), mul(b, b)
        symbols = Counter()
        for y in range(16):
            first = a ^ mul(y, b ^ mul(y, c))
            second = d ^ mul(y, e ^ mul(y, f))
            symbols[first | (second << 4)] += 1
        if b == c == 0:
            assert len(symbols) == 1
            constants.update(symbols)
            continue
        assert max(symbols.values()) <= 2
        # A nonconstant word needs three distinct symbols for >4 positions.
        for triple in combinations(sorted(symbols), 3):
            if sum(symbols[v] for v in triple) > 4:
                triples[triple] += 1
    assert len(constants) == 16
    # Triples absent from the counter can catch only constants. Smaller
    # bad sets can always be extended to triples without losing witnesses.
    worst = max([3] + [n + len(constants.intersection(t)) for t, n in triples.items()])
    assert worst < 4
    print(f"F16 outer code: 4096 inputs, worst count above 4 positions is {worst}")


def independent_maps():
    chosen = []
    fractions = []
    for _ in range(3):
        good = [(a, b) for a in range(128) for b in range(128)
                if rank(chosen + [a, b]) == len(chosen) + 2]
        fractions.append(Fraction(len(good), 128**2))
        assert fractions[-1] >= Fraction(1, 2)
        chosen.extend(good[0])
    counts = Counter(pack([(x & a).bit_count() % 2 for a in chosen], 1)
                     for x in range(128))
    assert len(counts) == 64 and set(counts.values()) == {2}
    print("Onto fractions on nested kernels:", ", ".join(map(str, fractions)))


def prefixes(rejected, h):
    """The first coordinates are the low bits throughout the script."""
    assert len(rejected) <= 1 << h
    first = set()
    probability = Fraction(0)
    for j in range(1, h + 2):
        mask = (1 << (2 * j)) - 1
        counts = Counter(x & mask for x in rejected)
        heavy = {p for p, n in counts.items() if (n << j) > (1 << h)}
        new = {p for p in heavy if all((i, p & ((1 << (2 * i)) - 1)) not in first
                                       for i in range(1, j))}
        first.update((j, p) for p in new)
        probability += Fraction(len(new), 1 << (2 * j))
        yield j, heavy, len(new)
    assert probability <= Fraction(1, 2)
    assert heavy == set(counts)


def rank_prefixes():
    # 8 by 6 binary matrices of rank at most one. Test the first two
    # rows restricted to four columns. No weight cutoff in this example.
    rejected = {pack([v if u >> i & 1 else 0 for i in range(8)], 6)
                for u in range(256) for v in range(64)}
    assert len(rejected) == 16066
    levels = []
    for j, heavy, new in prefixes(rejected, 20):
        if heavy:
            assert j > 5
            assert all(rank((p & 15, p >> 6 & 15)) < 2 for p in heavy)
            if new:
                levels.append(j)
    print(f"Rank prefixes: {len(rejected)} matrices, first excess levels {levels}")


def graph_prefixes():
    for m, h, k, modulus in ((18, 8, 3, 0b1011), (21, 9, 4, 0b10011)):
        graph = set()
        for a, b in product(range(1 << k), repeat=2):
            blocks = [a, b]
            while k * len(blocks) < m:
                blocks.append(multiply(a, blocks[-1], modulus))
            graph.add(pack(blocks, k) & ((1 << m) - 1))
        guard = {0} | {1 << i for i in range(m)}
        guard.update((1 << i) | (1 << j) for i, j in combinations(range(m), 2))
        rejected = graph | guard
        levels = list(prefixes(rejected, h))
        # At small sizes the cutoff alone may exceed an early budget.
        # Check the graph separately and then the exact exceptional prefixes.
        for j, heavy, _ in prefixes(graph, h):
            assert not heavy if j <= h else len(heavy) == len(graph)
            if j <= k:
                for p in range(1 << (2 * j)):
                    room = 2 - p.bit_count()
                    tail = m - 2 * j
                    cutoff = sum(comb(tail, i) for i in range(room + 1))
                    overlap = sum(x % (1 << (2 * j)) == p for x in graph & guard)
                    expected = (1 << (2 * k - 2 * j)) + cutoff - overlap
                    assert (p in levels[j - 1][1]) == (expected > 1 << (h - j))
        size = 1 << (2 * (h + 1))
        counts = [0] * size
        for x in graph:
            p = x % size
            counts[p] += 1
            assert p in levels[-1][1]
        bias = Fraction(max(map(abs, walsh(counts)[1:])), len(graph))
        blocks_used = (2 * (h + 1) + k - 1) // k
        assert bias <= Fraction(blocks_used - 2, 1 << k)
        early = [j for j, heavy, _ in levels if j <= k and heavy]
        print(f"Power graph m={m}: {len(rejected)} with cutoff, "
              f"early excess {early}, terminal bias {bias}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so the checks are enabled.")
    shared_rows(product_law())
    indexed_hybrid()
    outer_code()
    independent_maps()
    rank_prefixes()
    graph_prefixes()
