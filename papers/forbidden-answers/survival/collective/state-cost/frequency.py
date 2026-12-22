"""Finite checks for 'How often do two indices disagree?'

Run python3 -B frequency.py with assertions enabled, Python 3.10 or later.
All probabilities and determinants are exact. The small response model
uses four positions, eight colors and two chunks of one group.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random


def det(matrix):
    """Integer determinant by fraction-free elimination."""
    rows = [list(row) for row in matrix]
    sign = previous = 1
    n = len(rows)
    for i in range(n - 1):
        if not rows[i][i]:
            p = next((p for p in range(i + 1, n) if rows[p][i]), None)
            if p is None:
                return 0
            rows[i], rows[p] = rows[p], rows[i]
            sign = -sign
        pivot = rows[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                x = rows[j][k]*pivot - rows[j][i]*rows[i][k]
                assert x % previous == 0
                rows[j][k] = x // previous
        previous = pivot
    return sign*rows[-1][-1] if rows else 1


def check_gram(rows, weights, max_fail, indices):
    """Check all list lengths and principal minors on a given subfamily."""
    cols = range(len(indices))
    a = len(indices)
    assert a > max_fail
    mass = sum(weights)
    values = [[row[i] for i in indices] for row in rows]
    dist = [[sum(p*(row[i] != row[j]) for p, row in zip(weights, values))
             for j in cols] for i in cols]
    centered = [[a*x - sum(row) for x in row] for row in values]
    gram = [[sum(p*row[i]*row[j] for p, row in zip(weights, centered))
             for j in cols] for i in cols]
    # The integer matrix is a^2 times the unnormalized centered Gram matrix.
    sums = list(map(sum, dist))
    for i, j in product(cols, repeat=2):
        assert 2*gram[i][j] == a*(sums[i] + sums[j]) - sum(sums) - a*a*dist[i][j]
    previous = 1
    checked = 0
    for r in range(1, a + 1):
        volume_sum = symmetric = 0
        best_miss = mass
        for subset in combinations(cols, r):
            block = [[gram[i][j] for j in subset] for i in subset]
            numerator = det(block)
            volume = det([[x+1 for x in row] for row in block]) - numerator
            assert volume >= 0 and numerator >= 0
            assert det([[x+2 for x in row] for row in block]) == numerator + 2*volume
            miss = sum(p for row, p in zip(values, weights) if not any(row[j] for j in subset))
            best_miss = min(best_miss, miss)
            if volume:
                assert miss * (a-max_fail)**2 * volume <= numerator
            else:
                assert not numerator
            volume_sum += volume
            symmetric += numerator
            checked += 1
        assert volume_sum == a*previous
        assert best_miss * (a-max_fail)**2 * a * previous <= symmetric
        if not symmetric:
            assert best_miss == 0
        previous = symmetric
    return checked


def gram_tests():
    # Allow two misses among five for more varied low-rank cases.
    valid = [r for r in product(range(2), repeat=5) if sum(r) >= 3]
    checks = classes = 0
    for rows in combinations_with_replacement(valid, 3):
        for size in range(3, 6):
            for subset in combinations(range(5), size):
                checks += check_gram(rows, (1, 2, 4), 2, subset)
                classes += 1
    # Also test the original seven-eighths threshold and unequal weights.
    rng = Random(197)
    for _ in range(24):
        rows = [tuple(int(i != j) for j in range(8)) for i in range(9)]
        weights = [rng.randrange(1, 23) for _ in rows]
        checks += check_gram(rows, weights, 1, tuple(range(8)))
        classes += 1
    print("Centered distances:", classes, "subfamilies,", checks, "principal minors")


def partner(v):
    # Exchange two two-bit fields and flip the high bit.
    # This is an involution between opposite halves outside the exceptions.
    if v in (0, 32):
        return v
    return ((v ^ 32) & 32) | ((v & 24) >> 2) | ((v & 6) << 2) | (v & 1)


def attempt_failures(family, v, phase):
    """Pack four bits per index. Index zero is always bad in this ordinary orbit."""
    result = 15
    a, b = v >> 3, partner(v) >> 3
    if a == b:
        return result
    for z in range(1, 16):
        color = z >> 1
        if color not in (a, b):
            continue
        parity = int(color != (a, b)[family])
        flags = phase | (((phase.bit_count() ^ parity) & 1) << 3)
        result |= flags << (4*z)
    return result


def complete(first, second):
    """Bit z is one if the complete test misses at z."""
    def all_four(word):
        return (word & (word >> 1) & (word >> 2) & (word >> 3)) & 0x1111111111111111
    both = all_four(first) | all_four(second)
    return sum(((both >> (4*i)) & 1) << i for i in range(16))


def within_class(histogram):
    # Largest set of indices at distance zero, and actual best single index.
    signatures = {tuple((word >> i) & 1 for word in histogram) for i in range(16)}
    multiplicities = Counter(tuple((word >> i) & 1 for word in histogram) for i in range(16))
    assert set(multiplicities) == signatures
    return max(multiplicities.values()), min(
        sum(count for word, count in histogram.items() if word >> i & 1)
        for i in range(16))


def joint_laws():
    assert all(partner(partner(v)) == v for v in range(64))
    assert all(v in (0, 32) or v >> 5 != partner(v) >> 5 for v in range(64))
    arrays = [[[attempt_failures(f, v, u) for u in range(8)] for v in range(64)]
              for f in range(2)]
    # For every proposal, all indices and both chunks, compare each proper panel.
    masks = [(15 ^ (1 << i)) * 0x1111111111111111 for i in range(4)]
    panels = 0
    for v, w in product(range(64), repeat=2):
        for mask in masks:
            def panel(f):
                return sorted((x & mask, y & mask) for x, y in zip(arrays[f][v], arrays[f][w]))
            assert panel(0) == panel(1)
            panels += 1
    print("Conditional panels:", panels, "equal laws with one position hidden")

    # An entire orbit in the same order, jointly for all indices, is preserved.
    for v in range(64):
        assert arrays[0][partner(v)] == arrays[1][v]
    aggregate = []
    for family in range(2):
        cells = [Counter() for _ in range(64)]
        for v, w in product(range(64), repeat=2):
            cell = cells[(v >> 3)*8 + (w >> 3)]
            for x, y in zip(arrays[family][v], arrays[family][w]):
                outcome = complete(x, y)
                assert outcome.bit_count() <= 5
                cell[outcome] += 1
        aggregate.append(sum(cells, Counter()))
        quality = list(map(within_class, cells))
        if not family:
            assert all(size > 5 for size, miss in quality)
            assert all(miss == 0 for size, miss in quality)
        else:
            assert any(miss > 0 for size, miss in quality)
            assert all(size <= 5 for size, miss in quality if miss > 0)
        print("Family", "AB"[family], "best miss using visible colors:",
              Fraction(sum(miss for size, miss in quality), sum(aggregate[-1].values())))
    assert aggregate[0] == aggregate[1]
    print("Unconditional complete outcomes:", sum(aggregate[0].values()), "inputs, equal histograms")


def label_test():
    # Four positions, two families, four tag bits per field, six outside bits.
    # Check every label and both changed blocks, including plain tables.
    default = 1 << 38
    seen = set()
    for field in range(8):
        for z in range(16):
            if z == 0 and field:
                continue
            for v, block in product(range(64), range(2)):
                table = ((z << (4*field)) << 6) | v
                label = (((v << 3 | field) << 4 | z) << 1) | block
                assert label < default and label not in seen
                seen.add(label)
                restored = ((label >> 1 & 15) << (4*(label >> 5 & 7) + 6)) | (label >> 8)
                assert restored == table and label & 1 == block
    print("Toy labels:", len(seen), "distinct spare messages with exact recovery")


def matching_tests():
    from itertools import permutations
    # Uniform bijections of five words in each half. Two selected left targets
    # are kept unexposed. A probe of a right word may reveal its partner.
    # Once the probes avoid both targets their partners are still uniform.
    counts = {}
    avoided = 0
    for perm in permutations(range(5)):
        # Probe right word 0, then choose a second right word from its answer.
        first = perm.index(0)
        if first < 2:
            continue
        second = perm.index(first)
        if second < 2:
            continue
        avoided += 1
        counts.setdefault((first, second), Counter())[perm[:2]] += 1
    assert avoided == 36 and len(counts) == 6
    assert all(len(hist) == 6 and set(hist.values()) == {1} for hist in counts.values())
    print("Adaptive matching:", len(counts), "surviving transcripts,", avoided, "completions")

    # A query may repeat an old orbit, and a new orbit keeps its own trigger.
    tested = 0
    for q in range(7):
        den = 2*(q+1)
        for mask in range(1 << q):
            silent = fresh_hit = 0
            for flags in range(1 << (q+1)):
                if mask & flags:
                    continue
                weight = (den-1)**(q+1-flags.bit_count())
                silent += weight
                if flags >> q:
                    fresh_hit += weight
            assert fresh_hit*den == silent
            assert 2*silent >= den**(q+1)
            tested += 1
    print("Fresh orbit:", tested, "silence and trigger probabilities")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    gram_tests()
    joint_laws()
    label_test()
    matching_tests()

