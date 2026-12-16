"""Finite checks for lookup.tex. These use small dimensions, not asymptotic constants."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb


def gf_mul(x, y, b):
    modulus = {2: 7, 3: 11, 4: 19}[b]
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x >> b:
            x ^= modulus
    return result


def affine(w, u, v, b, a):
    return (gf_mul(w, u, b) ^ v) & ((1 << a) - 1)


def affine_checks():
    count = 0
    for b in (2, 3, 4):
        q = 1 << b
        for a in range(1, b + 1):
            values = [[affine(w, u, v, b, a) for w in range(q)]
                      for u, v in product(range(q), repeat=2)]
            for i, j in combinations(range(q), 2):
                counts = Counter((row[i], row[j]) for row in values)
                assert len(counts) == 1 << (2 * a)
                assert set(counts.values()) == {q*q >> (2*a)}
                count += len(counts)
    # Check every subset of an eight-word group, including the empty one.
    rows = [[affine(w, u, v, 3, 2) for w in range(8)]
            for u, v in product(range(8), repeat=2)]
    checks = 0
    for mask, target in product(range(256), range(4)):
        hits = [sum(row[j] == target for j in range(8) if mask >> j & 1)
                for row in rows]
        mean = Fraction(mask.bit_count(), 4)
        assert sum(hits) == 64 * mean
        assert sum(h*h for h in hits) == 64 * (mean*mean + mean * Fraction(3, 4))
        checks += 1
    print(f"Affine suffix: {count} joint counts, {checks} exact variances")


def step(u, v, move, b):
    # The first eight of sixteen choices are holds.
    if move < 8:
        return u, v
    direction = -1 if move & 4 else 1
    j = move & 1
    if move & 2:
        v += direction * (2*u + j)
    else:
        u += direction * (2*v + j)
    return u % (1 << b), v % (1 << b)


def lookup(tag, fetch, b, a, spacing):
    group, word = divmod(tag, 1 << b)
    address, offset = divmod(group, b)
    block = fetch(address)
    u, v = divmod(block & ((1 << (2*b)) - 1), 1 << b)
    block >>= 2*b
    for _ in range(offset * spacing):
        u, v = step(u, v, block & 15, b)
        block >>= 4
    return affine(word, u, v, b, a)


def restarts():
    # Compare one addressed lookup with a full sequential table expansion.
    cases = 0
    for b, spacing in [(2, 1), (3, 2), (4, 3)]:
        q = 1 << b
        for move in range(16):
            assert len({step(u, v, move, b) for u, v in product(range(q), repeat=2)}) == q*q
        width = 2*b + 4*(b-1)*spacing
        for salt in range(16):
            table = [((salt + j*71 + 421)**7) % (1 << width) for j in range(5)]
            reference = []
            for block in table:
                u, v = (block >> b) % q, block % q
                for pos in range(b):
                    reference.extend(affine(w, u, v, b, 2) for w in range(q))
                    if pos + 1 != b:
                        for t in range(spacing):
                            shift = 2*b + 4*(pos*spacing+t)
                            u, v = step(u, v, (block >> shift) % 16, b)
            for tag, expected in enumerate(reference):
                accessed = []

                def fetch(j):
                    accessed.append(j)
                    return table[j]

                assert lookup(tag, fetch, b, 2, spacing) == expected
                assert accessed == [tag // (q*b)]
                cases += 1
    print(f"Restarts: {cases} addressed evaluations, one block each")


def markers():
    # A two-element list, two different common words, four distinct
    # arguments over F_4. Enumerate all coefficient choices for cubics.
    checks = 0
    for d0, d1 in product(range(2), repeat=2):
        arguments = [2*i + (w ^ d) for w in range(2) for i, d in enumerate([d0, d1])]
        assert len(set(arguments)) == 4
        counts = Counter()
        for coefficients in product(range(4), repeat=4):
            image = []
            for x in arguments:
                y = 0
                for c in coefficients:
                    y = gf_mul(x, y, 2) ^ c
                image.append(y)
            counts[tuple(image)] += 1
        assert len(counts) == 256 and set(counts.values()) == {1}
        checks += len(counts)
    # Directly enumerate markers among hits. Compare to the binomial
    # mixture of independent occupancies and check the repeat union bound.
    laws = 0
    for length in range(1, 7):
        counts = Counter()
        for outputs in product(range(4), repeat=length):
            hits = [v >> 1 for v in outputs if v & 1]
            counts[len(hits), len(set(hits))] += 1
        for h in range(length+1):
            for unique in range(3):
                ways = (int(h == 0), 2 * int(h > 0), max(0, 2**h-2))[unique]
                assert counts[h, unique] == comb(length, h) * 2**(length-h) * ways
                laws += 1
    for l in range(1, 6):
        hist = Counter(l - len(set(row)) for row in product(range(8), repeat=l))
        for v in range(1, l+1):
            assert sum(c for j, c in hist.items() if j >= v) <= comb(l, v) * l**v * 8**(l-v)
    print(f"Markers: {checks} interpolation images, {laws} exact occupancy counts")


def adaptive_example():
    # Six input bits, one prefix bit, one appended bit, three adaptive
    # reads. The observer stops after the first read to form its tag set.
    xs = tuple(range(64))
    F = [x.bit_count() & 1 for x in xs]
    # Modulo complementation, the four low bits and F determine the
    # representative. Deliberately identify two tags to charge a duplicate.
    tags = [(x if x < 32 else 63 ^ x) & 15 for x in xs]
    tags = [0 if z == 1 else z for z in tags]

    def split(face, j, bit):
        return tuple(x for x in face if (x >> j) & 1 == bit)

    def max_over_trees(depth, score):
        @lru_cache(None)
        def solve(face, remaining, levels):
            if levels == 0:
                return score(face)
            return max(sum(solve(split(face, j, bit), remaining - {j}, levels - 1)
                           for bit in (0, 1)) for j in remaining)
        return solve(xs, frozenset(range(6)), depth)

    def advantage(outputs, size):
        # Scale the ideal-minus-real mass by 64 at each leaf.
        return Fraction(sum(max_over_trees(3, lambda face:
                            max(0, len(face)//size - sum(outputs[x] == y for x in face)))
                            for y in range(size)), 64)

    def duplicates(face, y):
        values = [tags[x] for x in face if F[x] == y]
        return len(values) - len(set(values))

    base = advantage(F, 2)
    loss = Fraction(sum(max_over_trees(1, lambda face: duplicates(face, y))
                        for y in range(2)), 64)
    assert base == 0 and loss == Fraction(1, 16)

    # All possible sets of accepted inputs in a two-read continuation.
    @lru_cache(None)
    def decisions(face, available, levels):
        if not levels:
            return {(), face}
        out = set()
        for j in available:
            left, right = (decisions(split(face, j, i), available - {j}, levels-1)
                           for i in (0, 1))
            out.update(tuple(sorted(a+b)) for a in left for b in right)
        return out

    mask_set = set()
    tested = 0
    for j, b, y in product(range(6), range(2), range(2)):
        face = split(xs, j, b)
        full_loss = duplicates(face, y)
        for subset in decisions(face, frozenset(range(6)) - {j}, 2):
            assert duplicates(subset, y) <= full_loss
            mask_set.add(sum(1 << z for z in {tags[x] for x in subset if F[x] == y}))
            tested += 1
    errors = []
    for trial in range(16):
        table = [(19 + 73*trial) % 256, (39 + 59*trial) % 256]
        extra = [lookup(z, table.__getitem__, 2, 1, 1) for z in range(16)]
        refined = [2*F[x] + extra[tags[x]] for x in xs]
        gap = advantage(refined, 4)
        colours = sum((1 << j) for j in range(16) if extra[j])
        deficit = max(abs(mask.bit_count() - 2*(mask & colours).bit_count())
                      for mask in mask_set)
        bound = base + loss + Fraction(deficit, 16)
        assert gap <= bound
        errors.append((gap, bound))
    assert min(bound for _, bound in errors) < 1
    print(f"Adaptive: {tested} subset tests, {len(mask_set)} tag sets, duplicate cost {loss}")
    print(f"Toy tables: {len(errors)}, minimum gap {min(g for g, _ in errors)}, "
          f"maximum gap {max(g for g, _ in errors)}")


if __name__ == "__main__":
    affine_checks()
    restarts()
    markers()
    adaptive_example()
