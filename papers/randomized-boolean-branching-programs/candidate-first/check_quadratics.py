"""Exact finite checks for Quadratic maps under adaptive exposure (Python 3.10+).

The examples verify counting identities, including the nonindependence of
quadratic evaluations. They do not establish the asymptotic bounds.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from check_rank import basis, dot, rank, span


def column_test():
    # For each of 64 second halves, use an arbitrary output permutation.
    # The inversion is used by the observer alone. The prefix has 4 bits.
    total = strict = 0
    for b in range(64):
        rows = [((j + 1) * (b + j + 3)) % 64 for j in range(4)]
        original = [sum(dot(a, v) << j for j, v in enumerate(rows))
                    ^ (b & 15) for a in range(64)]
        labels = [((v << 2 | ((a * a + b * a) >> 2 & 3)) * (2 * b + 1)
                   + b) % 64 for a, v in enumerate(original)]
        inv = pow(2 * b + 1, -1, 64)
        for y in range(64):
            core = ((y - b) * inv % 64) >> 2
            hull = [a for a, v in enumerate(original) if v == core]
            col = [a for a, v in enumerate(labels) if v == y]
            assert set(col) <= set(hull)
            assert not hull or len(hull) == 1 << (6 - rank(rows))
            total += len(hull)
            strict += len(col) < len(hull)
    assert total == 2**14

    # Four affine lines in 257 positions. Each line is a possible column.
    trials = 0
    for seed in range(256):
        patterns = [(13 * x + seed) % 256 for x in range(257)]
        columns = [tuple((w >> j & 1) for w in patterns) for j in range(8)]
        i, j = next((i, j) for i, j in combinations(range(257), 2)
                    if all(row[i] == row[j] for row in columns))
        for c, t in product(range(4), range(2)):
            base, v = columns[2*c:2*c + 2]
            assert base[i] ^ (t & v[i]) == base[j] ^ (t & v[j])
            trials += 1
        assert sum(u == v for u, v in product(range(2), repeat=2)) == 2
    print(f"Columns: 4096 relabelled fibres, {strict} strict containments, "
          f"hull mass {total}, {trials} covered inputs")


def outer(u, v):
    return sum(v << (8 * i) for i in range(u.bit_length()) if u >> i & 1)


def tensor_checks(square, order):
    # Small input cubes. The tensor row sets have ranks 7 and 9.
    if square:
        points = [(8 + i, 8 + i) for i in range(8)]
        description = "Quadratic"
    else:
        points = list(product(range(4, 8), repeat=2))
        description = "Separate"
    tensors = [outer(u, v) for u, v in points]
    size = len(tensors)

    @lru_cache(None)
    def row_rank(mask):
        return rank(tensors[i] for i in range(size) if mask >> i & 1)

    # Count midpoint target zero. The normalization is 4 I - 1 per factor.
    def expanded(indices):
        masks = [0]
        for j in indices:
            masks.extend([mask | 1 << j for mask in masks])
        return sum((-4)**j.bit_count() // 4**row_rank(mask)
                   for j, mask in enumerate(masks))

    @lru_cache(None)
    def closure(mask):
        rows = [tensors[j] for j in range(size) if mask >> j & 1]
        l = rank(rows)
        return sum(rank(rows + [v]) == l for v in tensors)

    total = survived = distinct = paired = 0
    for indices in combinations_with_replacement(range(size), order):
        counts = Counter(indices)
        factor = factorial(order) // prod(factorial(n) for n in counts.values())
        mask = sum(1 << j for j in counts)
        l = row_rank(mask)
        contribution = expanded(indices)
        total += factor * contribution
        if any(c == 1 and row_rank(mask ^ (1 << j)) < l for j, c in counts.items()):
            assert contribution == 0
            continue
        r = rank(points[j][0] for j in counts)
        s = rank(points[j][1] for j in counts)
        assert r + s <= order
        assert abs(contribution) <= 2**order * 4**(order - l)
        if square:
            assert r == s <= order // 2
            assert closure(mask) <= (r + 1) * 2**(l - r)
        else:
            assert closure(mask) <= (order + 1)**2 * 2**(2*l - r - s)
        survived += 1
        distinct += len(counts) == order
        paired += factor

    # Enumerate all coefficient choices via the row span of truth tables.
    # Each table in the span has the same number of coefficient preimages.
    rows = (sum((u >> j & 1) << i for i, u in enumerate(tensors))
            for j in range(max(tensors).bit_length()))
    words = span(basis(rows))
    exact = sum((4 * (size - (x | y).bit_count()) - size)**order
                for x in words for y in words)
    assert exact == total * len(words)**2 and distinct > 0
    print(f"{description}: moment {order} on {len(words)**2} two-bit maps, "
          f"{survived} surviving multisets ({distinct} distinct-point), "
          f"{paired} ordered tuples, centered moment {total}")


def affine_matrices():
    # Exhaust all affine maps from a two-bit side to two-by-two matrices.
    hist = Counter()
    for c, u, v in product(range(16), repeat=3):
        values = (c, c ^ u, c ^ v, c ^ u ^ v)
        bad = sum(rank([w & 3, w >> 2]) < 2 for w in values)
        hist[bad] += 1
        for w in values:
            sols = Counter(dot(w & 3, x) + 2 * dot(w >> 2, x) for x in range(4))
            if len(sols) == 4:
                assert set(sols.values()) == {1}
    triples = 0
    tables = {(c, c ^ u, c ^ v, c ^ u ^ v) for c, u, v in product(range(16), repeat=3)}
    for indices in combinations(range(4), 3):
        projection = {tuple(entry[j] for j in indices) for entry in tables}
        assert len(projection) == 16**3
        triples += len(projection)
    assert sum(hist.values()) == 4096
    print(f"Small side: {triples} independent matrix triples, "
          f"failure histogram {[hist[j] for j in range(5)]}")


def test_weights():
    # Output bits computed with two adaptive input parity queries.
    # A query in the second layer can depend on the first answer.
    n = 6
    size = 1 << n
    chars = [[1 - 2*dot(s, x) for x in range(size)] for s in range(size)]
    trials = 0
    largest_min = 0
    for a in range(1, size, 7):
        columns = [[dot(x, (b if dot(x, b ^ a) else 3*b) % size)
                    for x in range(size)] for b in (3, 5, 17)]
        # First query b^a reveals exactly which expression is needed.
        out = [sum(col[x] << i for i, col in enumerate(columns)) for x in range(size)]
        for masks in combinations(range(8), 5):
            costs = []
            for u, v in combinations(masks, 2):
                parity = [1 - 2*dot(u ^ v, y) for y in out]
                spectrum = [sum(z * w for z, w in zip(row, parity)) for row in chars]
                assert sum(h*h for h in spectrum) == size**2
                changes = sum(parity[x] != parity[x ^ (1 << j)]
                              for j in range(n) for x in range(size))
                assert sum(s.bit_count() * h*h for s, h in enumerate(spectrum)) == size * changes
                costs.append(changes)
            assert sum(costs) <= len(costs) * size * 15 // 4
            largest_min = max(largest_min, min(costs))
            assert min(costs) < 4 * size
            trials += 1
    print(f"Walsh: {trials} mask sets, {trials * 10} spectra, "
          f"largest minimum cost {largest_min}/{size}")


def small_bias():
    # GF(16), modulus X^4+X+1.
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x = x << 1 ^ (19 if x & 8 else 0)
            y >>= 1
        return z

    words = []
    for u, v in product(range(16), repeat=2):
        word = 0
        for j in range(9):
            word |= (v & 1) << j
            v = mul(u, v)
        words.append(word)
    for mask in range(1, 512):
        total = sum(1 - 2 * dot(mask, w) for w in words)
        assert 0 <= total <= 16 * (mask.bit_length() - 1)
    print("Small bias: 256 seeds, 511 nonempty coefficient parities")


if __name__ == "__main__":
    column_test()
    tensor_checks(True, 8)
    tensor_checks(False, 6)
    affine_matrices()
    test_weights()
    small_bias()
