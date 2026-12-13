"""Exact finite checks for Tri-Sum-And and the repeated-product argument.

Python 3.10+ and the standard library only. Binary vectors are integer masks.
All phase calculations use exponents modulo four, with no floating point.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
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


def product_blocks():
    """Compare direct polarisation after row differences with W^T M W.

    A row belongs to one class of size at most three or is already affine.
    The representative of each class is its first row. Enumerating all
    labelled partitions covers other representative choices up to relabelling.
    """
    def classes(n):
        if not n:
            yield ()
            return
        i = 1 << (n - 1)
        for groups in classes(n - 1):
            yield groups  # the new row is affine
            yield groups + (i,)
            for j, g in enumerate(groups):
                if g.bit_count() < 3:
                    yield groups[:j] + (g | i,) + groups[j+1:]

    n = 5
    coords = list(combinations(range(n), 2))
    layouts = []
    for groups in classes(n):
        reps = [g & -g for g in groups]

        def change(y):
            z = y
            for g, r in zip(groups, reps):
                if y & r:
                    z ^= g ^ r
            return z

        table = [change(y) for y in range(1 << n)]
        require(all(table[table[y]] == y for y in range(1 << n)))
        require([table[r] for r in reps] == list(groups))
        layouts.append((groups, reps, table))

    count = 0
    for mask in range(1 << len(coords)):
        pairs = [p for i, p in enumerate(coords) if mask >> i & 1]
        m = polar([0] * n, pairs)
        values = [phase([0] * n, pairs, y) // 2 for y in range(1 << n)]
        images = [apply(m, y) for y in range(1 << n)]
        for groups, reps, inv in layouts:
            for i, j in combinations(range(len(groups)), 2):
                u, v = reps[i], reps[j]
                entry = values[inv[u ^ v]] ^ values[inv[u]] ^ values[inv[v]]
                require(entry == dot(groups[i], images[groups[j]]))
            count += 1
    print(f"Product blocks on five rows: {len(layouts)} layouts, {count} polar matrices and layouts.")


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



def binary_spaces(n):
    """Enumerate row-reduced generator matrices exactly once."""
    for d in range(n + 1):
        for pivots in combinations(range(n), d):
            free = [(i, j) for i in range(d) for j in range(pivots[i] + 1, n)
                    if j not in pivots]
            for mask in range(1 << len(free)):
                rows = [1 << p for p in pivots]
                for k, (i, j) in enumerate(free):
                    if mask >> k & 1:
                        rows[i] |= 1 << j
                yield rows


def has_disjoint_bases(masks, count, taken=0, start=0):
    """Choose disjoint column bases by exhaustive search, independently of support."""
    if count == 0:
        return True
    for i in range(start, len(masks)):
        if not (taken & masks[i]) and has_disjoint_bases(
                masks, count - 1, taken | masks[i], i + 1):
            return True
    return False


def affine_weights():
    # Test the support hypothesis for all subspaces by checking the kernels
    # of projections, then independently search for disjoint coordinate bases.
    n = 6
    spaces = 0
    passing, cosets = Counter(), Counter()
    for basis in binary_spaces(n):
        d = len(basis)
        spaces += 1
        ranks = [rank([row & mask for row in basis]) for mask in range(1 << n)]
        bases = [mask for mask, r in enumerate(ranks) if r == d == mask.bit_count()]
        space = [0]
        for row in basis:
            space += [v ^ row for v in space]
        for s in range(2, n + 1):
            hereditary = all(s * (d - r) <= n - mask.bit_count()
                             for mask, r in enumerate(ranks))
            # The empty basis can be used repeatedly.
            require(hereditary == (d == 0 or has_disjoint_bases(bases, s)))
            if not hereditary:
                continue
            passing[s] += 1
            remaining = set(range(1 << n))
            while remaining:
                a = min(remaining)
                translate = {a ^ v for v in space}
                remaining -= translate
                cosets[s] += 1
                for p, q in [(1, 2), (51, 100), (3, 4)]:
                    # Clear denominators in sum rho^weight <= (1 + rho^s)^d.
                    lhs = sum(p**v.bit_count() * q**(n - v.bit_count()) for v in translate)
                    rhs = (q**s + p**s)**d * q**(n - s*d)
                    require(lhs <= rhs)
    require(spaces == 2825 and passing[2] == 923 and cosets[2] == 12488)
    print(f"Six-bit subspaces: {spaces}. Support criterion agrees with disjoint bases.")
    for s in range(2, n + 1):
        print(f"  s = {s}: {passing[s]} spaces, {cosets[s]} translates.")
    print("  Weight bound verified at 1/2, 51/100 and 3/4.")

    # The full space has support 4 and dimension 2, yet a one-dimensional
    # subspace lives on one coordinate. The relaxed assertion would be false.
    bad = [0b0000, 0b0001, 0b1110, 0b1111]
    require(sum(1 << (4 - v.bit_count()) for v in bad) == 27 > 25)
    print("  Full-support-only control at 1/2: 27/16 exceeds 25/16.")


def repeated_directions():
    # Every mixed second difference modulo two is also a repeated third
    # difference modulo four. Include arbitrary odd unary coefficients.
    rng = Random(41104)
    edges = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)]
    total = seen = 0
    for _ in range(64):
        labels = [bits(rng.sample([j for j in range(7) if j not in e], 3)) for e in edges]
        h = [rng.randrange(4) for e in edges]
        # Meeting edges ensure that the fourth differences vanish.
        terms = [(i, j) for i, j in combinations(range(len(edges)), 2)
                 if set(edges[i]) & set(edges[j]) and rng.randrange(2)]

        def f(x):
            y = apply(labels, x)
            for i, (u, v) in enumerate(edges):
                y ^= (((x >> u) & (x >> v)) & 1) << i
            return phase(h, terms, y)

        for u, v in product(range(7), repeat=2):
            value = derivative3(f, rng.randrange(128), 1 << u, 1 << u, 1 << v)
            expected = sum(h[i] for i, e in enumerate(edges) if set(e) == {u, v}) % 2
            require(value == 2 * expected)
            total += 1
            seen += expected
    require(0 < seen < total)
    print(f"Repeated third differences: {total}, nonzero: {seen}.")


def product_pair_law():
    # With endpoints 8, 9 fixed, the two labels are independent
    # triples drawn from the other eight positions. For a fixed 6-set each
    # partition into a first triple and its complement occurs exactly once.
    labels = [bits(t) for t in combinations(range(8), 3)]
    counts = Counter(u ^ v for u, v in product(labels, repeat=2) if not u & v)
    require(counts == Counter({bits(t): comb(6, 3) for t in combinations(range(8), 6)}))
    print(f"Repeated product: {len(labels)**2} ordered label pairs, "
          f"{sum(counts.values())} disjoint, {len(counts)} equally likely unions.")


def xorsat_witness():
    """Enclose G_k by exact Taylor bounds on exp(-z) for the example in 8.4."""
    k = 6
    density = Fraction(99870, 100000)**2

    def bounds(x):
        z = k * density * x**(k - 1)
        term = Fraction(1)
        value = z - (k - 1) * density * x**k  # constant 1 cancels
        for i in range(1, 42):
            term *= -z / i
            value += term
        # The degree-41 remainder is positive and the degree-42 one negative.
        return value, value - term * z / 42

    left = bounds(Fraction(1))
    right = bounds(Fraction(9974, 10000))
    require(left[0] < left[1] < Fraction(-8, 100000))
    require(right[1] > right[0] > Fraction(2, 100000))
    print("XORSAT, c = 0.99870: G(1) < -8/100000, G(0.9974) > 2/100000.")


def critical_example():
    pairs = [(0, 1), (2, 3), (4, 5)]
    rows = [(first + (s,), second)
            for first, second in zip(pairs, pairs[1:] + pairs[:1])
            for s in (6, 7)]
    require(len({bits(t) for t, _ in rows}) == 6)
    require(all(len(set(t + e)) == 5 for t, e in rows))

    def test(y):
        a, b, c = [dot(z, y) for z in (3, 12, 48)]
        return (1 ^ a ^ b) & (1 ^ b ^ c)

    count = 0
    for x in range(256):
        y = 0
        for i, (triple, (u, v)) in enumerate(rows):
            value = dot(x, bits(triple)) ^ ((x >> u) & (x >> v) & 1)
            y |= value << i
        require(all(dot(z, y) == dot(192, x) for z in (3, 12, 48)))
        count += test(y)
    uniform = sum(map(test, range(64)))
    require(count == 256 and uniform == 16)
    print(f"Six distinct triples: {count}/256 on seeds and {uniform}/64 on uniform words.")


if __name__ == "__main__":
    fourier_and_basis()
    product_blocks()
    fourth()
    cubic()
    visibility()
    affine_weights()
    repeated_directions()
    product_pair_law()
    xorsat_witness()
    critical_example()
