"""Exact finite checks for Fooling near-maximal parity decision trees.

Vectors are integers with coordinate zero in the low bit. A matrix is a
tuple of row vectors. All enumeration is for checking small examples only.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def apply(rows, x):
    return sum(((x & a).bit_count() & 1) << i for i, a in enumerate(rows))


def sums(rows):
    """List all row combinations in coefficient order, including repeats."""
    out = [0]
    for a in rows:
        out += [x ^ a for x in out]
    return out


def basis(vectors):
    seen = {0}
    out = []
    for x in sorted(vectors):
        if x not in seen:
            out.append(x)
            seen.update([y ^ x for y in seen])
    return tuple(out)


@lru_cache(None)
def kernel(rows, n):
    return basis(x for x in range(1 << n) if not apply(rows, x))


@lru_cache(None)
def spaces(n, j):
    return sorted({tuple(sorted(sums(v))) for v in combinations(range(1, 1 << n), j)
                   if len(set(sums(v))) == 1 << j})


def transpose(rows, n):
    return tuple(apply(rows, 1 << i) for i in range(n))


def verify_cells(maps, n, k):
    """Count all seeds and vector inputs. Compare (2) against actual ranks."""
    counts = Counter(x for rows in maps for x in sums(rows))
    total = sum(counts.values())
    assert total == len(maps) << len(maps[0])
    errors, tested = [], 0
    for j in range(k + 1):
        for space in spaces(n, j):
            equations = basis(space)
            good = sum(len({apply(matrix, x) for x in space}) == 1 << j
                       for matrix in maps)
            if j == k:
                errors.append(Fraction(len(maps) - good, len(maps)))
            for matrix in maps:
                rank_ok = len({apply(matrix, x) for x in space}) == 1 << j
                images = [apply(equations, v) for v in matrix]
                assert rank_ok == (len(set(sums(images))) == 1 << j)
            masses = Counter()
            for x, weight in counts.items():
                masses[apply(equations, x)] += weight
            for b in range(1 << j):
                assert masses[b] * (1 << j) * len(maps) >= good * total
                tested += 1
    return counts, max(errors), tested


def multiply(x, y, modulus):
    product_xy = 0
    while y:
        if y & 1:
            product_xy ^= x
        x <<= 1
        if x.bit_length() == modulus.bit_length():
            x ^= modulus
        y >>= 1
    return product_xy


def verify_field(modulus):
    q = 1 << (modulus.bit_length() - 1)
    for a in range(1, q):
        assert {multiply(a, b, modulus) for b in range(q)} == set(range(q))


def polynomial_example(g, modulus, j, h):
    # The binary irreducible g stays irreducible over GF(2^d) when gcd(w,d)=1.
    w, d = g.bit_length() - 1, modulus.bit_length() - 1
    assert gcd(w, d) == 1
    verify_field(g)
    verify_field(modulus)
    q = 1 << d
    length = (j + h - 1) // h

    def evaluate(f, s):
        result = 0
        for i in range(length):
            value = 0
            for a in reversed(range(w)):
                value = multiply(value, s, modulus) ^ ((f >> a) & 1)
            result |= value << (d * i)
            for _ in range(h):
                f = multiply(f, f, g)
        return result

    maps = []
    for s in range(q):
        columns = tuple(evaluate(1 << i, s) for i in range(w))
        rows = transpose(columns, length * d)
        assert all(apply(rows, x) == evaluate(x, s) for x in range(1 << w))
        maps.append(rows)

    bound = (w - 1) * ((1 << h) - 1) * length
    assert 2 * bound < q
    for space in spaces(w, j):
        image_sum = sum(len({apply(matrix, x) for x in space}) for matrix in maps)
        assert image_sum >= (q - bound) << j
    counts, eta, tested = verify_cells(maps, w, j)
    assert 0 < eta <= Fraction(2 * bound, q)
    print(f"Polynomial map w={w}, d={d}, h={h}, j={j}: {len(spaces(w,j))} spaces, "
          f"{tested} affine cells, {sum(counts.values())} seeds, worst rank failure {eta}.")


def partitions(remaining, cells):
    if not remaining:
        yield ()
        return
    first = min(remaining)
    for cell in cells:
        if first in cell and cell <= remaining:
            for tail in partitions(remaining - cell, cells):
                yield (cell,) + tail


def adaptive_example():
    # The root asks x_0. Its two children ask x_1 and x_2, respectively.
    # Each index fails on exactly one of the two query spans.
    maps = [kernel((v,), 3) for v in (2, 3, 4, 5)]
    for matrix in maps:
        assert sum(len({apply(matrix, x) for x in sums((1, v))}) == 4
                   for v in (2, 4)) == 1
    counts, eta, tested = verify_cells(maps, 3, 2)
    assert eta == Fraction(1, 2)
    total = sum(counts.values())
    universe = frozenset(range(8))
    cells = {frozenset(y ^ x for y in space)
             for j in range(4) for space in spaces(3, j) for x in universe}

    def distance(partition):
        diff = [Fraction(len(cell), 8) - Fraction(sum(counts[x] for x in cell), total)
                for cell in partition]
        tv = sum(max(v, 0) for v in diff)
        assert tv == sum(map(abs, diff)) / 2
        tail = Fraction(sum(len(cell) == 1 for cell in partition), 8)
        assert tv <= eta * (1 - tail) + tail
        return tv

    tree = [frozenset(x for x in universe if apply((1, 2 << a), x) == a + 2 * b)
            for a, b in product(range(2), repeat=2)]
    actual = distance(tree)
    assert actual == Fraction(1, 8)
    values = [distance(p) for p in partitions(universe, cells)]
    print(f"Three bits: {tested} low-rank cells, {len(values)} affine partitions, "
          f"worst TV {max(values)}. Adaptive tree TV {actual}, no common good index.")


def verify_projection():
    # Factor by the intermediate image U=DV. Enumerate every 3-by-4 D
    # and two-space V, then every 2-by-3 E on every distinct image.
    images = Counter()
    for d in product(range(16), repeat=3):
        table = [apply(d, x) for x in range(16)]
        for space in spaces(4, 2):
            image = tuple(sorted(table[x] for x in space))
            if len(set(image)) == 4:
                images[image] += 1
    assert set(images) == set(spaces(3, 2))
    triples = 0
    for image, count in images.items():
        perp = kernel(basis(image), 3)
        for e in product(range(8), repeat=2):
            b = kernel(e, 3)[:1]
            assert len(b) == 1
            if apply(e, perp[0]):
                assert {apply(b, x) for x in image} == {0, 1}
                triples += count

    duals = 0
    for k in (1, 2, 3):
        for space in spaces(4, k):
            v = kernel(basis(space), 4)
            for size in range(5 - k):
                for p in product(range(16), repeat=size):
                    t = kernel(p, 4)[:4 - size]
                    assert len(t) == 4 - size
                    if len({apply(p, x) for x in sums(v)}) == 1 << size:
                        assert len({apply(t, x) for x in space}) == 1 << k
                        duals += 1
    print(f"Projection: {triples} successful (V,D,E) triples and {duals} "
          "successful final dual compressions.")


def budget(n, k, u):
    log_n = (n - 1).bit_length()
    length = u + 3 * log_n + 6
    q = min(n, 5 * length * ((k + 4 * length - 1) // (4 * length)))
    r, steps = q - k, 0
    assert 0 <= r <= n - k and 4 * r <= k + 20 * length
    while r >= 20 * length:
        b = (3 * r + 1) // 2
        for j, available in ((r, b), (b - r, b - r // 2)):
            assert 5 * length * ((j + 4 * length - 1) // (4 * length)) <= available
        r = (r + 1) // 2
        steps += 1
        assert r == (q - k + (1 << steps) - 1) >> steps
    assert (1 + 2 * steps) * 4 * n * n <= 1 << (length - u - 1)
    cost = k + r + 5 * length * ((q < n) + 2 * steps)
    assert cost <= k + (25 + 10 * steps) * length
    return steps, min(cost, n)


def verify_budgets():
    tested, gaps, circuit_gaps, most = 0, 0, 0, 0
    for i in range(3, 81):
        for n in (2**i - 1, 2**i, 2**i + 1):
            log_n = (n - 1).bit_length()
            for u in (1, log_n, max(1, n // 4096), n):
                for k in (1, n // 10 + 1, n // 2, 3 * n // 4, n - 1, n):
                    steps, _ = budget(n, k, u)
                    most = max(steps, most)
                    tested += 1
            threshold = 65536 * (1 + log_n)
            for gap in (threshold, threshold + 1, n // 160000, n // 3, n):
                if not threshold <= gap <= n:
                    continue
                u = gap // 4096
                steps, cost = budget(n, n - gap + u, u)
                assert steps <= 12 and 2 * cost <= 2 * n - gap and 8192 * u >= gap
                gaps += 1
                if gap == n // 160000:
                    b = n // 700
                    assert 7 * b * 100 <= n
                    # Each of the three leaf-count terms is at most 2^(n-gap-2).
                    assert n >= 80000 * (gap + 2) and b >= 4 * (gap + 2)
                    circuit_gaps += 1
    print(f"Seed accounting: {tested} parameter triples, up to {most} rounds, "
          f"{gaps} gap tests including {circuit_gaps} for 2.49n.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    polynomial_example(0b10011, 0b100101, 2, 1)
    polynomial_example(0b100101, 0b1000011, 3, 2)
    adaptive_example()
    verify_projection()
    verify_budgets()
