"""Finite checks for choices.tex, using Python 3.10+ and check_origins.py."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from random import Random

from check_origins import add, ceil_log, orbit, scale, trace_inverse


def trees():
    """Compare counting with a budget of final sets to direct tree enumeration."""
    n, d, m = 5, 3, 2
    inputs = range(1 << n)
    table = [x % (1 << m) for x in inputs]
    Random(94).shuffle(table)
    limits = (1, 2, 4)
    totals = [0] * len(limits)

    @cache
    def partitions(mask, word):
        if mask.bit_count() == d:
            return [((mask, word),)]
        out = []
        for i in range(n):
            bit = 1 << i
            if mask & bit:
                continue
            left = partitions(mask | bit, word)
            right = partitions(mask | bit, word | bit)
            out.extend(a + b for a, b in product(left, right))
        return out

    all_trees = partitions(0, 0)
    assert len(all_trees) == 6480
    for leaves in all_trees:
        counts = Counter(mask for mask, _ in leaves)
        # Test the entropy bound with exact integer arithmetic. Multiplying
        # by 2^d and exponentiating avoids floating point logarithms.
        for cutoff in (1, 2):
            listed = {mask for mask, c in counts.items() if c << cutoff >= 1 << d}
            missed = sum(c for mask, c in counts.items() if mask not in listed)
            assert len(listed) <= 1 << cutoff
            denom = 1
            for c in counts.values():
                denom *= c**c
            assert denom << (cutoff * missed) <= 1 << (d * (1 << d))
            outside = 0
            for i in range(0, len(leaves), 2):
                first, second = leaves[i:i + 2]
                # Siblings share their set and differ on the last bit.
                assert first[0] == second[0]
                before = first[0] ^ first[1] ^ second[1]
                if not any(before & mask == before for mask in listed):
                    outside += 2
            assert outside <= missed
    print("Both entropy cutoffs and the omitted-prefix bound hold for all 6480 trees.")
    for y in range(1 << m):
        @cache
        def payoff(mask, word):
            return max(0, sum((1 << m) * int(table[x] == y) - 1
                              for x in inputs if x & mask == word))

        @cache
        def optimize(mask, word):
            if mask.bit_count() == d:
                return {frozenset([mask]): payoff(mask, word)}
            best = {}
            for i in range(n):
                bit = 1 << i
                if mask & bit:
                    continue
                left, right = optimize(mask | bit, word), optimize(mask | bit, word | bit)
                for (a, u), (b, v) in product(left.items(), right.items()):
                    family = a | b
                    best[family] = max(best.get(family, 0), u + v)
            return best

        direct = {}
        for tree in all_trees:
            family = frozenset(mask for mask, _ in tree)
            score = sum(payoff(mask, word) for mask, word in tree)
            direct[family] = max(direct.get(family, 0), score)
        assert direct == optimize(0, 0)
        for i, limit in enumerate(limits):
            totals[i] += max(v for family, v in direct.items() if len(family) <= limit)
    advantages = [Fraction(x, 1 << (n + m)) for x in totals]
    assert advantages == sorted(advantages)
    print(f"All {len(all_trees)} five-bit trees agree with the recursion for every candidate.")
    print("Exact advantages for 1, 2, 4 final sets = " + ", ".join(map(str, advantages)))


def repeated_tags():
    """Four tags with 16 different shifts each on one six-dimensional face."""
    a, _, c = orbit((1, 1, 1))
    tags = [add(scale(a, 128), scale(c, w)) for w in range(4)]
    poles = set()
    points = []
    for i, tag in enumerate(tags):
        for v in range(16):
            point = add(tag, (v, 0, 0))
            poles.update(orbit(point))
            points.append((i, v, point))
    assert len(poles) == 3 * len(points)
    counts = [Counter() for _ in range(256)]
    for _, _, point in points:
        for u in range(256):
            counts[u][trace_inverse(add(point, (u, 0, 0))) & 3] += 1
    assert all(sum(row.values()) == 64 for row in counts)
    # A shift of the common origin by a low nibble permutes the 16 points per tag.
    for u in range(256):
        for v in range(16):
            assert counts[u] == counts[u ^ v]
    print("64 points with four repeated tags give 192 distinct poles and invariant face counts.")


def gf8_mul(a, b):
    # X^3 + X + 1
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return value


def polynomials():
    """A degree-four statistic of the hit indicators uses four-wise independence."""
    def statistic(hits):
        bins = [sum(hits[start:start + 2]) for start in range(0, 8, 2)]
        return (sum((size - 1)**2 for size in bins) - 2)**2

    values = Counter()
    moment = 0
    for coeffs in product(range(8), repeat=4):
        hits = []
        for x in range(8):
            w = 0
            for coefficient in coeffs:
                w = gf8_mul(w, x) ^ coefficient
            hits.append(w & 1)
        values[tuple(hits)] += 1
        moment += statistic(hits)
    independent = sum(statistic(bits) for bits in product(range(2), repeat=8))
    assert Fraction(moment, 8**4) == Fraction(independent, 1 << 8)
    assert len(values) < 1 << 8  # the entire table need not be independent
    print("Fourth-degree bin statistic agrees for 4096 cubics and 256 independent tables.")


def supports():
    """Check the support argument and the ceiling in the final-set count."""
    # Punctured simplex code. Nonzero words have weight 16.
    words = [sum(((v & i).bit_count() & 1) << (i - 1) for i in range(1, 32))
             for v in range(32)]
    for b in range(1, 6):
        union = 0
        for word in words[1:1 << b]:
            assert word.bit_count() == 16
            union |= word
        assert union.bit_count() * (1 << (b - 1)) == ((1 << b) - 1) * 16
    for d in range(1, 6):
        leaves = 1 << d
        for T in range(d + 1):
            a = min(d, T)
            exact = sum(comb(leaves << a, i) for i in range(leaves + 1))
            assert exact <= 1 << ((a + 2) * leaves)
    print("Subcode support identity and short-tree leaf counts verified.")


def budgets():
    """Check representative large dimensions without constructing any large field."""
    cases = 0
    for D in (160, 300, 641, 1000):
        n = 1 << D
        for d in (1, 3, D // 3, D, D**3, D**3 + 1, (1 << (2 * D // 3)) - 1):
            g = ceil_log(2 * (n - d + 2))
            r = (d + 2) * D
            for T in (0, 1, (g - 1) // 4):
                u = 6
                P = 1 << T
                Q = 1 << ceil_log(P * d * D)
                if d > D**3:
                    needed = 4 * (8 * (T + u + 1)) * (4 * D)
                elif d < Q.bit_length():
                    a = min(T, d)
                    H = 10 * ((1 << a) * (1 + d - a) * D + (1 << d) * (1 + T))
                    needed = 8 * (H + u)
                else:
                    j = (Q // P >> u) + 1
                    H = d * D + d + j * (2 + T + u)
                    needed = 8 * (H + u)
                assert needed <= (n - r) // r
                cases += 1
    print(f"All {cases} projected-polynomial coefficient budgets fit.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    trees()
    repeated_tags()
    polynomials()
    supports()
    budgets()
