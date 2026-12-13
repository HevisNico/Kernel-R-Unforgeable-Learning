"""Exact finite checks for Quadratic tests of the Tri-Sum-And generator.

Python 3.10+ and the standard library only. Binary vectors are integer masks.
All phase calculations use exponents modulo four, with no floating point.
"""

from itertools import combinations, product
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def dot(x, y):
    return (x & y).bit_count() & 1


def apply(rows, x):
    return sum(dot(r, x) << i for i, r in enumerate(rows))


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def phase(h, pairs, y):
    single = sum(c for i, c in enumerate(h) if y >> i & 1)
    cross = sum(1 for i, j in pairs if y >> i & 1 and y >> j & 1)
    return (single + 2 * cross) % 4


def polar(h, pairs):
    rows = [(c & 1) << i for i, c in enumerate(h)]
    for i, j in pairs:
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i
    return rows


def fourier_and_basis():
    vectors = range(8)
    bases = [b for b in product(vectors, repeat=3) if rank(b) == 3]
    coords = list(combinations(range(3), 2))
    changes = phases = 0
    for h in product(range(4), repeat=3):
        for mask in range(8):
            pairs = [p for i, p in enumerate(coords) if mask >> i & 1]
            m = polar(h, pairs)
            q = [phase(h, pairs, x) for x in vectors]
            r = rank(m)
            nonzero = 0
            for u in vectors:
                counts = [0] * 4
                for x in vectors:
                    counts[(q[x] + 2 * dot(u, x)) % 4] += 1
                sq = (counts[0] - counts[2]) ** 2 + (counts[1] - counts[3]) ** 2
                if sq:
                    require(sq * 2**r == 64)
                    nonzero += 1
            require(nonzero == 2**r)
            phases += 1
            for basis in bases:
                rows = []
                for a in basis:
                    row = 0
                    for j, b in enumerate(basis):
                        value = (q[a ^ b] - q[a] - q[b]) % 4
                        require(value == 2 * dot(a, apply(m, b)))
                        row |= (value // 2) << j
                    rows.append(row)
                require(rank(rows) == r)
                changes += 1
    print(f"Mod-four phases on three bits: {phases}, invertible changes: {changes}.")


def fourth():
    # The exact average over V of (-1)^(UMV) is 2^(-weight(UM)).
    # U has iid Bernoulli(1/4) entries. Denominator is 4^4 * 2^4.
    total = 0
    tight = [0] * 5
    for columns in product(range(16), repeat=4):
        r = rank(columns)
        num = sum(3 ** (4 - u.bit_count()) * 2 ** (4 - apply(columns, u).bit_count())
                  for u in range(16))
        require(num * 8**r <= 4096 * 7**r)
        tight[r] += int(num * 8**r == 4096 * 7**r)
        total += 1
    print(f"Fourth differences: {total} four-by-four binary cuts.")
    print("  Equality in the (7/8)^rank bound by rank 0 through 4:", tight)


def bits(indices):
    return sum(1 << i for i in indices)


def derivative3(f, x, a, b, c):
    return (f(x ^ a ^ b ^ c) - f(x ^ a ^ b) - f(x ^ a ^ c) - f(x ^ b ^ c)
            + f(x ^ a) + f(x ^ b) + f(x ^ c) - f(x)) % 4


def cubic():
    rng = Random(41103)
    # A four-cycle, a second pair of meeting edges and an isolated edge.
    edges = [(0, 1), (1, 2), (2, 3), (3, 0), (3, 4), (4, 5), (6, 7)]
    a = len(edges)
    n = 10
    avoid = [set(e) | set().union(*(set(f) for f in edges if set(e) & set(f)))
             for e in edges]
    slices = crosses = quartic_pairs = nonzero = 0
    for trial in range(96):
        def label(e):
            return bits(rng.sample([j for j in range(n) if j not in e], 3))

        parities = [label(e) for e in edges]
        # The first affine coordinate cancels a repeated product.
        # The second represents a product with a pinned endpoint.
        affine = [label(edges[0]) ^ parities[0], label((8,)) ^ ((trial & 1) << 8)]
        labels = parities + affine
        size = len(labels)
        constant = rng.randrange(1 << size)
        products = [bits(e) for e in edges]

        def output(x):
            z = apply(labels, x) ^ constant
            return z ^ sum(int(x & p == p) << j for j, p in enumerate(products))

        h = [rng.randrange(4) for _ in range(size)]
        pairs = [(i, j) for i, j in combinations(range(size), 2)
                 if (j >= a or set(edges[i]) & set(edges[j])) and rng.randrange(2)]
        if trial % 2:
            # The two perfect matchings have the same seed quartic.
            pairs += [(0, 2), (1, 3)]
            quartic_pairs += 1
        m = polar(h, pairs)
        values = [phase(h, pairs, output(x)) for x in range(1 << n)]
        for i, (u, v) in enumerate(edges):
            for w in set(range(n)) - avoid[i]:
                t = derivative3(values.__getitem__, rng.randrange(1 << n),
                                1 << u, 1 << v, 1 << w)
                require(t == 2 * dot(m[i], apply(labels, 1 << w)))
                slices += 1
                nonzero += int(t == 2)

        # Remove the product block and test the contraction on ker(B)^2.
        h = [c & 2 for c in h[:a]] + h[a:]
        pairs = [(i, j) for i, j in pairs if j >= a]
        r = [row >> a for row in polar(h, pairs)[:a]]
        kernel = [x for x in range(1 << n) if not apply(affine, x)]
        values = [phase(h, pairs, output(x)) for x in range(1 << n)]
        for _ in range(64):
            x, z = (rng.randrange(1 << n) for _ in range(2))
            u, v = rng.choice(kernel), rng.choice(kernel)
            az = apply(r, apply(affine, z))
            val = sum((((u >> i) & (v >> j)) ^ ((v >> i) & (u >> j))) & 1
                      for k, (i, j) in enumerate(edges) if az >> k & 1) % 2
            require(derivative3(values.__getitem__, x, u, v, z) == 2 * val)
            crosses += 1
    require(0 < nonzero < slices)
    print(f"Cubic slices: {slices}, nonzero: {nonzero}.")
    print(f"  Cases with cancelling quartic matchings: {quartic_pairs}.")
    print(f"  Contractions with two kernel directions: {crosses}.")


def visibility():
    # For single parity equations the kernel has basis e_0 + e_i.
    total = 0
    for d in (3, 6):
        base = [1 | (1 << i) for i in range(1, d)]
        forms = []
        for u, v in product(range(d), repeat=2):
            col = bits(i for i, x in enumerate(base) if x >> u & 1)
            row = bits(i for i, x in enumerate(base) if x >> v & 1)
            forms.append(sum(col << (j * (d - 1)) for j in range(d - 1) if row >> j & 1))
        count = 0
        for weight in range(1, d):
            for support in combinations(forms, weight):
                x = 0
                for t in support:
                    x ^= t
                require(x != 0)
                count += 1
        # A star of exactly d edges is invisible on this product of kernels.
        x = 0
        for f in forms[:d]:
            x ^= f
        require(x == 0)
        print(f"Parity kernels of length {d}: {count} visible nonempty blocks below weight {d}.")
        total += count
    print(f"  Total {total}. A full star vanishes at both weight thresholds.")


if __name__ == "__main__":
    fourier_and_basis()
    fourth()
    cubic()
    visibility()
