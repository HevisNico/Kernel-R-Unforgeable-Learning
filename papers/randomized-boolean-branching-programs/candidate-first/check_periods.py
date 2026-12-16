"""Exact checks for The cost of linear periods. Python 3.10+.

All examples are finite. The upper and lower bounds for growing k use
the proofs in periods.tex.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod

from check_rank import basis, dot, ev, rank, span


def spaces(n):
    codes = {frozenset([0])}
    for v in range(1, 1 << n):
        codes.update([w | {v ^ x for x in w} for w in codes if v not in w])
    return codes


def support(w):
    mask = 0
    for v in w:
        mask |= v
    return mask


def code_checks(codes):
    projections = greedy = 0
    for w in codes:
        d = len(w).bit_length() - 1
        rows = basis(sorted(w))
        s = 0
        for mask in range(64):
            if mask.bit_count() != 3:
                continue
            mult = Counter(x & mask for x in w)
            lost = d - rank(x & mask for x in rows)
            assert set(mult.values()) == {1 << lost}
            s = max(s, lost)
            projections += 1
        for r in range(s + 1, d + 1):
            # Impose d-r zeros. Check the averaging inequality before rounding.
            cut = basis(x for x in sorted(w) if x >> (6 - d + r) == 0)[:r]
            assert len(cut) == r
            p = Fraction((1 << (r - s - 1)) - 1, (1 << r) - 1)
            assert (6 - d + r) * (1 - p) > 3
        if d < 2:
            continue
        # Find a small support by minimizing the exact conditional mean.
        target = (d + 1) // 2

        def mean(vs):
            size = len(vs)
            uncovered = support(w).bit_count() - support(vs).bit_count()
            zero = Fraction((1 << (d - target)) - 1, (1 << (d - size)) - 1)
            return support(w).bit_count() - uncovered * zero

        chosen = []
        for _ in range(target):
            choices = [(mean(chosen + [v]), v) for v in w if v not in span(chosen)]
            assert sum(x for x, _ in choices) == len(choices) * mean(chosen)
            new_mean, v = min(choices)
            assert new_mean <= mean(chosen)
            chosen.append(v)
            greedy += 1
        assert support(chosen).bit_count() <= mean([])
    assert len(codes) == 2825
    print(f"Codes: {len(codes)} binary subspaces, {projections} erasure tests, "
          f"{greedy} conditional expectations")


def test_cosets():
    # k=8, m=10, t=2 and s=1, so J=2. Use a public period supported
    # inside the first half. All candidate/prefix pairs are counted.
    period = 0b11010101
    rows = defaultdict(set)
    for a, b in product(range(256), repeat=2):
        leader = min(a, a ^ period)
        tag = (b * b + (b >> 3)) % 8
        y = (leader ^ ((3 * b) & 127)) + (tag << 7)
        rows[y, b >> 2].add((a, b))
    early = real = ideal = total = 0
    for key in product(range(1024), range(64)):
        inputs = rows[key]
        reps = {(min(a, a ^ period), b) for a, b in inputs}
        assert len(inputs) == 2 * len(reps)
        total += len(reps)
        if len(reps) >= 2:
            early += 1
            ideal += 2
        else:
            vectors = [period] + [x for x, _ in reps]
            i, j = next((i, j) for i, j in combinations(range(8), 2)
                        if all((v >> i ^ v >> j) & 1 == 0 for v in vectors))
            assert all((a >> i ^ a >> j) & 1 == 0 for a, b in inputs)
            ideal += 1
        real += len(inputs)
    assert total == 2**15 and 2 * early <= total and real == 2**16
    gap = 1 - Fraction(ideal, 2**17)
    assert gap >= Fraction(1, 4)
    print(f"Cosets: 65536 candidate/prefix pairs, {total} representatives, "
          f"{early} early stops, exact gap {gap}")


def mul(a, b):
    # GF(8) with modulus X^3 + X + 1.
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return v


def test_rows_and_product(codes):
    maps = []
    for c, d, e in product(range(8), repeat=3):
        table = []
        for x in range(8):
            v = mul(x, x)
            table.append(mul(c, x) ^ mul(d, v) ^ mul(e, mul(v, v)))
        assert all(table[x ^ z] == table[x] ^ table[z] for x in range(8) for z in range(8))
        maps.append(table)
    triples = 0
    for args in combinations(range(1, 8), 3):
        if rank(args) == 3:
            assert len({tuple(row[x] for x in args) for row in maps}) == 512
            triples += 1
    group = [mul(x >> 3, x & 7) for x in range(64)]
    characters = faces = 0
    for w in codes:
        if len(w) < 16:
            continue
        for c in sorted({min(x ^ u for u in w) for x in range(64)}):
            for mask in range(1, 8):
                total = sum(1 - 2*dot(mask, group[c ^ u]) for u in w)
                assert 8 * abs(total) <= 4 * len(w)
                characters += 1
            faces += 1
    print(f"Sampler: {triples} independent triples on 512 maps, "
          f"{characters} product characters on {faces} affine faces")


def test_weighted_hits():
    # Quotient from six bits to five. One hidden period occupies bits 0 and 5.
    words = range(64)
    z = [((x & 7) ^ (x >> 5)) for x in words]
    v = [x >> 3 & 3 for x in words]
    g = [(x & 1) & (x >> 1) for x in z]
    assert len(set(zip(z, v))) == 32
    maps = [[mul(a, x) ^ c for x in range(8)]
            for a, c in product(range(8), repeat=2)]
    checks = strict = repeated = 0
    for fixed in combinations(range(6), 2):
        mask = sum(1 << i for i in fixed)
        mult = 1 if mask & 33 else 2
        for b in sorted({x & mask for x in words}):
            for j in sorted(set(range(6)) - set(fixed)):
                for value in (0, 1):
                    for group in (0, 1):
                        keep = [x for x in words if (x & mask) == b and x >> j & 1 == value
                                and g[x] == group]
                        pairs = Counter((z[x], v[x]) for x in keep)
                        assert max(pairs.values(), default=0) <= mult
                        repeated += any(r == 2 for r in pairs.values())
                        per_z = Counter(z[x] for x in keep)
                        predicted = sum(4*r*r for r in pairs.values()) - sum(
                            r*r for r in per_z.values())
                        for y in range(4):
                            hits = [sum(v[x] ^ (table[z[x]] & 3) == y for x in keep)
                                    for table in maps]
                            assert 4 * sum(hits) == 64 * len(keep)
                            variance = sum((4*u - len(keep))**2 for u in hits)
                            assert variance == 64 * predicted
                            assert predicted <= 4 * mult * len(keep)
                            strict += predicted < 4 * mult * len(keep)
                            checks += 1
    assert repeated > 0
    for a, b in product(maps, repeat=2):
        out = [v[x] ^ ((b if g[x] else a)[z[x]] & 3) for x in words]
        assert set(Counter(out).values()) == {16}
        assert all(out[x] == out[x ^ 33] for x in words)
    print(f"Groups: {checks} exact variances ({strict} strict), {repeated} "
          "repeated-image tests, 4096 balanced maps")


def test_weighted_moment():
    # Each quadratic on 3 bits takes the eight values of an even-parity
    # table. For each of 8 possible indices use a different [0,1] score.
    features = [sum(((x >> i) & (x >> j) & 1) << (3*t + u)
                    for t, i in enumerate(range(3)) for u, j in enumerate(range(3)))
                | (1 << 9) for x in range(8)]
    scalar = span(basis(sum(dot(row, 1 << j) << x for x, row in enumerate(features))
                        for j in range(10)))
    assert len(scalar) == 128
    # Scores are in half units, centred by subtracting the row average.
    weights = [(2, 0, 0, 0), (1, 0, 1, 0), (0, 2, 0, 1), (2, 0, 2, 0),
               (1, 0, 1, 1), (2, 1, 0, 0), (1, 2, 0, 0), (0, 0, 2, 1)]
    centered = [tuple(4 * a - sum(w) for a in w) for w in weights]
    moments = [0] * 9
    for a, b in product(scalar, repeat=2):
        total = sum(row[(a >> j & 1) + 2*(b >> j & 1)] for j, row in enumerate(centered))
        for d in (2, 4, 6, 8):
            moments[d] += total**d
    # Under independent values, all even moments through six agree.
    dist = Counter([0])
    for w in centered:
        dist = Counter({x: sum(dist[x-v] for v in w)
                        for x in {p+v for p in dist for v in w}})
    for d in (2, 4, 6, 8):
        independent = Fraction(sum(x**d * m for x, m in dist.items()), 4**8)
        exact = Fraction(moments[d], len(scalar)**2)
        correction = sum(prod(Fraction(sum((1-2*dot(w, j))*row[j] for j in range(4)), 4)
                              for row in centered) for w in range(1, 4))
        assert exact == independent + (factorial(8)*correction if d == 8 else 0)
    assert correction != 0
    print(f"Weighted moments: 16384 quadratic maps, orders 2 to 8, "
          f"order-eight correction {factorial(8)*correction}")


def test_radicals():
    # Pairs of arbitrary alternating forms on four bits. Check the kernel
    # of the polar maps and the linear extension used on page 11.
    terms = list(combinations(range(4), 2))
    q = [sum(((x >> i) & (x >> j) & 1) << t for t, (i, j) in enumerate(terms))
         for x in range(16)]
    actions = 0
    hist = Counter()
    for a, b in product(range(64), repeat=2):
        values = [ev([a, b], q[x]) ^ ev([13, 6], x) ^ 1 for x in range(16)]

        def polar(x, z):
            return values[x] ^ values[z] ^ values[x ^ z] ^ values[0]

        rad = [v for v in range(16) if all(polar(1 << j, v) == 0 for j in range(4))]
        kernel = [v for v in range(16) if all(polar(x, v) == 0 for x in range(16))]
        assert rad == kernel
        hist[4 - rank(rad)] += 1
        linear = [next(a for a in range(16) if all(
            dot(v, a) == ((values[v] ^ values[0]) >> j & 1) for v in rad)) for j in range(2)]
        mask = [min(x ^ v for v in rad) for x in range(16)]
        correction = {mask[x]: values[x] ^ ev(linear, x) for x in range(16)}
        for x in range(16):
            assert correction[mask[x]] ^ ev(linear, x) == values[x]
            actions += 1
    print(f"Polar maps: 4096 pairs, {actions} reconstructions, "
          f"minimum dimensions {dict(sorted(hist.items()))}")


if __name__ == "__main__":
    codes = spaces(6)
    code_checks(codes)
    test_cosets()
    test_rows_and_product(codes)
    test_weighted_hits()
    test_weighted_moment()
    test_radicals()
