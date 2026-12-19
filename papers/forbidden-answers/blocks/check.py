"""Exact finite checks for the path restriction argument. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import product


def covers(n, bits):
    zeros = bits ^ ((1 << n) - 1)
    return not (zeros & (zeros >> 1))


def count_table(n):
    """Count allowed covers directly for each choice of permissions."""
    covers_list = [z for z in range(1 << n) if covers(n, z)]
    table = [sum(z & mask == z for z in covers_list) for mask in range(1 << n)]
    assert all(bool(value) == covers(n, mask) for mask, value in enumerate(table))
    return table


def matchings(n):
    """The mass denominator is 3**(n+1). Bit i is the ith letter."""
    weights = Counter()
    for word in range(1 << (n+1)):
        mask = sum(1 << i for i in range(n-1) if (word >> i) & 7 == 1)
        assert not (mask & ((mask << 1) | (mask << 2)))
        weights[mask] += 2 ** (n+1-word.bit_count())
    assert sum(weights.values()) == 3 ** (n+1)
    for i in range(n-1):
        assert sum(w for m, w in weights.items() if m >> i & 1) == 4 * 3 ** (n-2)
    return weights


def orientations(n, weights):
    for mask, weight in weights.items():
        edges = [i for i in range(n-1) if mask >> i & 1]
        for flip in product((0, 1), repeat=len(edges)):
            rows = [i + f for i, f in zip(edges, flip)]
            cols = [i + 1 - f for i, f in zip(edges, flip)]
            yield rows, cols, weight


def rank(matrix, prime):
    pivots = {}
    for row in matrix:
        row = [a % prime for a in row]
        for i, vector in pivots.items():
            if row[i]:
                row = [(a - row[i] * b) % prime for a, b in zip(row, vector)]
        if any(row):
            i = next(i for i, a in enumerate(row) if a)
            inv = pow(row[i], -1, prime)
            pivots[i] = [inv * a % prime for a in row]
    return len(pivots)


def placement(value, positions):
    return sum(((value >> i) & 1) << pos for i, pos in enumerate(positions))


def restrictions(n, table, weights):
    """Check the target directly on all sampled minors, including the empty matching."""
    cap = (n+1) // 3
    denom = 3 ** (n+1) * 2 ** (2*cap)
    cases = []
    for rows, cols, mass in orientations(n, weights):
        k = len(rows)
        size = 1 << k
        left = placement(size-1, rows)
        right = placement(size-1, cols)
        fixed = ((1 << n) - 1) ^ left ^ right
        matrix = [[table[fixed | placement(x, rows) | placement(size-1-y, cols)]
                   for y in range(size)] for x in range(size)]
        assert all(bool(matrix[x][y]) == (x & y == y)
                   for x in range(size) for y in range(size))
        for p in (2, 3, 5):
            # Assign nonzero weights to accepted inputs, including in small fields.
            weighted = [[1 + (a % (p-1)) if a else 0 for a in row] for row in matrix]
            assert rank(weighted, p) == size
        # Exact denominator for both the random orientation and normalized rank.
        cases.append((left, right, mass << (2*cap - 2*k)))
    assert sum(w << left.bit_count() for left, _, w in cases) == denom
    return cases, denom


def partitions(n):
    """All set partitions, with arbitrary interleaving of their blocks."""
    if not n:
        yield ()
        return
    bit = 1 << (n-1)
    for blocks in partitions(n-1):
        yield blocks + (bit,)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block | bit,) + blocks[i+1:]


def all_blocks(n, cases, denom):
    best = [0] * (n+1)
    count = 0
    # Complementary orientations agree. Precompute every block contribution.
    merged = Counter()
    for left, right, weight in cases:
        merged[min(left, right), max(left, right)] += weight
    terms = []
    for (left, right), weight in merged.items():
        terms.append(([min((b & left).bit_count(), (b & right).bit_count())
                       for b in range(1 << n)], weight))
    for blocks in partitions(n):
        score = sum(weight << sum(exponents[b] for b in blocks)
                    for exponents, weight in terms)
        best[len(blocks)] = max(best[len(blocks)], score)
        count += 1
    for g in range(1, n+1):
        assert 0 < best[g] * 27 ** (g-1) <= denom * 26 ** (g-1)
    return count, [Fraction(x, denom) for x in best[1:]]


def affine_check(n, weights):
    # Keep the factor 1/2 for each pair of touched coordinates. Round only
    # the last unpaired factor 1/sqrt(2) up to 3/4.
    for block in range(1, 1 << n):
        m = block.bit_count()
        lhs = 0
        for mask, weight in weights.items():
            touched = ((mask | (mask << 1)) & block).bit_count()
            pairs, single = divmod(touched, 2)
            lhs += weight * (3**single << (2*m - pairs - 2*single))
        assert lhs * 27**(2*m-2) <= 3**(n+1) * 4**m * 26**(2*m-2)


def taylor_check():
    # Coefficient J-1 of z^i times z^(J-1-j) gives the identity matrix.
    for size in (2, 4, 8, 16):
        matrix = [[int(i + size-1-j == size-1) for j in range(size)]
                  for i in range(size)]
        assert rank(matrix, 3) == size


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that checks execute.")
    taylor_check()
    print("truncated products over F3: ranks 2, 4, 8, 16")
    assert 2 * 26**20 < 27**20
    bells = (1, 2, 5, 15, 52, 203, 877, 4140, 21147, 115975)
    for n, bell in enumerate(bells, 1):
        table = count_table(n)
        weights = matchings(n)
        cases, denom = restrictions(n, table, weights)
        count, best = all_blocks(n, cases, denom)
        affine_check(n, weights)
        assert count == bell
        print(f"n={n:2d}  permissions={len(table):4d}  oriented minors={len(cases):3d}"
              f"  partitions={count:6d}  affine subsets={len(table)-1:4d}")
    print("n=10 maximum expected normalized rank bound by number of blocks")
    print(" ".join(str(x) for x in best))
    n, b = 2**20, 20
    exponent = (n-1) // b
    floor_log = (27**exponent // 26**exponent).bit_length() - 1
    print(f"n={n}, b={b}: total dimension at least 2^{floor_log} (bound only)")


if __name__ == "__main__":
    main()
