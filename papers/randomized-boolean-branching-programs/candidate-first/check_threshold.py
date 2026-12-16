"""Finite checks for A threshold for additive encoders. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import shake_256
from itertools import combinations, product


def word(seed, width):
    return int.from_bytes(shake_256(str(seed).encode()).digest((width + 7) // 8),
                          "little") % (1 << width)


def masks(n, size):
    return [sum(1 << i for i in indices) for indices in combinations(range(n), size)]


def attack():
    # k=d=10, h=0, t=5. Choose matching P columns, read three bits
    # to filter, then look for two equal columns among the survivors.
    k, t = 10, 5
    stop = k - t
    fibres = [[] for _ in range(1 << (k-2))]
    for a in range(1 << k):
        fibres[((205 * a) % (1 << k)) >> 2].append(a)
    tests = survivor_total = real = ideal = failed = 0
    for fixed in range(1 << stop):
        # Six coordinates share a table.
        table = []
        for u in range(1 << t):
            bits = word((fixed, u), 5)
            table.append((bits & 15) | ((bits >> 4) * 0x3f0))
        groups = {}
        for j in range(k):
            groups.setdefault(tuple(p >> j & 1 for p in table), []).append(j)
        common = max(groups.values(), key=len)
        assert len(common) >= 6
        prefix = sum(1 << i for i in common[:3])
        for fibre in fibres:
            for reply in range(1 << k):
                if reply & ~prefix:
                    continue
                survivors = [row for row in fibre if (row & prefix) in (reply, prefix ^ reply)]
                survivor_total += len(survivors)
                tests += 1
                pair = next(((i, j) for i, j in combinations(common[3:], 2)
                             if all((row >> i ^ row >> j) & 1 == 0
                                    for row in survivors)), None)
                if pair is None:
                    failed += 1
                    continue
                i, j = pair
                ideal += 2  # two of the four independent answer pairs
                for p in table:
                    for row in survivors:
                        a = row ^ p
                        if a & prefix == reply:
                            assert not ((a >> i ^ a >> j) & 1)
                            real += 1
    assert survivor_total == tests and ideal == 2 * (tests - failed)
    print(f"Final choices: {tests}, real rows: {real}, ideal gap: "
          f"{Fraction(ideal, 4*tests)}")


def tree_gap(rows, n, d, a_bits, cut, short):
    """Exact ideal-minus-real optimum, in units of 1/len(rows)."""
    full = (1 << len(rows)) - 1
    ones = [sum((x >> j & 1) << i for i, x in enumerate(rows)) for j in range(n)]
    unit = len(rows) >> d
    assert unit << d == len(rows)

    @lru_cache(None)
    def visit(asked, active):
        depth = asked.bit_count()
        reads_a = (asked & ((1 << a_bits) - 1)).bit_count()
        if depth == d:
            deficit = unit - active.bit_count()
            gain = max(0, deficit)
            return gain, (gain if reads_a <= short else 0), (gain if reads_a > short else 0)
        best = [0, 0, 0]
        for j, mask in enumerate(ones):
            if asked >> j & 1:
                continue
            new = asked | (1 << j)
            hi = visit(new, active & mask)
            lo = visit(new, active & ~mask)
            for i in range(3):
                best[i] = max(best[i], hi[i] + lo[i])
        if depth == cut:
            ratios[reads_a] = max(ratios[reads_a], best[2])
        return tuple(best)

    ratios = Counter()
    total, early, late = visit(0, full)
    assert total <= early + late
    assert late <= (1 << cut) * max(ratios.values(), default=0)
    states = visit.cache_info().currsize
    visit.cache_clear()
    return total, early, states


def permutations():
    cases = states = fibres = 0
    for k, h, loss in ((3, 0, 1), (4, 0, 2), (4, 1, 2), (4, 2, 2),
                       (5, 0, 3), (5, 1, 3), (5, 2, 3), (5, 3, 3)):
        for seed in range(3):
            m, width = k - loss, k - h
            length = 1 << (loss - h)
            index = [i | (word(("R", i, seed), m) << (loss-h)) for i in range(length)]
            p = [word(("P", b, seed), width) for b in range(1 << (k + h))]
            short = min(2, loss - h)
            shallow, _, _ = tree_gap(index, width, short, width, 0, short)
            parts = [[] for _ in range(1 << m)]
            for x in range(1 << (2*k)):
                b = x >> width
                u = (x & ((1 << width) - 1)) ^ p[b]
                i = u % length
                y = (u ^ index[i]) >> (loss-h)
                assert x == ((b << width) | (p[b] ^ index[i] ^ (y << (loss-h))))
                parts[y].append(x)
            first = None
            for y, part in enumerate(parts):
                assert set(part) == {x ^ (y << (loss-h)) for x in parts[0]}
                total, early, visited = tree_gap(part, 2*k, k, width, k-2, short)
                assert early <= shallow << (k + h)
                if first is None:
                    first = total
                assert first == total
                states += visited
                fibres += 1
            cases += 1
    print(f"Permutations: {cases}, exact adaptive optima: {fibres}, tree states: {states}")


def late_switch():
    # k=d=3, cut after one B read. Four remaining b's, eight possible
    # shifts each. Only leaves making two A reads count in this deficit.
    n, d = 5, 2
    table = {}
    for p in product(range(8), repeat=4):
        rows = [(b << 3) | (u ^ v) for b, v in enumerate(p) for u in (0, 7)]
        # For this list, the first answer splits the two rows. Evaluate
        # the best second A test separately at each first reply.
        greatest = 0
        for first in range(3):
            total = 0
            for reply in range(2):
                live = [x for x in rows if (x >> first) & 1 == reply]
                assert len(live) == 4
                total += max(abs(2 - sum((x >> j) & 1 for x in live))
                             for j in range(3) if j != first)
            greatest = max(greatest, total)
        table[p] = greatest
        # A tree that reads B here has at most one A read on the
        # affected path. Give it zero for that branch in the recursion.
        def visit(xs, choices, depth):
            if depth == d:
                return max(0, 2 - len(xs))
            return max(sum(visit([x for x in xs if x >> j & 1 == answer],
                                 choices - {j}, depth + 1)
                           for answer in (0, 1)) if j < 3 else 0
                       for j in choices)

        assert greatest == visit(rows, set(range(n)), 0)
    comparisons = 0
    for p, score in table.items():
        for i in range(4):
            for new in range(8):
                if p[i] < new:
                    # At most the two rows at this index can change.
                    assert abs(score - table[p[:i] + (new,) + p[i+1:]]) <= 2
                    comparisons += 1
    print(f"Continuation maxima: {len(table)}, single-shift changes: {comparisons}, "
          f"mean deficit: {Fraction(sum(table.values()), 8 * len(table))}")


def list_properties():
    counts = deletions = 0
    for table in product(range(4), repeat=4):
        rows = [i | (v << 2) for i, v in enumerate(table)]
        for j in range(5):
            for mask in masks(4, j):
                hist = Counter(row & mask for row in rows)
                assert sum(hist.values()) == 4
                counts += 1
                for cap in (1, 2):
                    overflow = sum(max(0, v-cap) for v in hist.values())
                    # Keep at most cap rows per bin. Re-use that truncation
                    # on every refinement of this projection.
                    kept = [row for idx, row in enumerate(rows)
                            if sum((x & mask) == (row & mask)
                                   for x in rows[:idx]) < cap]
                    assert len(kept) == 4 - overflow
                    for finer in range(16):
                        if finer & mask == mask:
                            assert max(Counter(x & finer for x in kept).values()) <= cap
                    deletions += 1
    print(f"Projection counts: {counts}, truncations: {deletions}")


def apply_matrix(rows, x):
    return sum(((row & x).bit_count() & 1) << j for j, row in enumerate(rows))


def rank_and_cosets():
    # A and B have four bits. The index is the one-bit syndrome.
    syndrome = (0b1011,)
    g = (0b01, 0b10, 0b11, 0b01)
    shifts = [apply_matrix(g, x) for x in range(4)]
    good = bad = toeplitz = 0
    matrices = [tuple((a >> i) & 15 for i in range(4)) for a in range(128)]
    for left in range(1, 16):
        law = Counter(sum(((apply_matrix(m, 1 << j) & left).bit_count() & 1) << j
                          for j in range(4)) for m in matrices)
        assert len(law) == 16 and set(law.values()) == {8}
        toeplitz += 1
    for m in matrices:
        for j in range(5):
            for s, t in product(masks(4, j), repeat=2):
                v = [b for b in range(16) if not b & ~t and not apply_matrix(syndrome, b)]
                image = {(apply_matrix(m, b) ^ z) & s for b in v for z in shifts}
                for fixed in range(16):
                    if fixed & t:
                        continue
                    law = Counter((apply_matrix(m, b ^ fixed) ^ z) & s
                                  for b in v for z in shifts)
                    if len(image) == 1 << j:
                        assert len(law) == 1 << j and len(set(law.values())) == 1
                        assert min(law.values()) * (1 << j) == len(v) * len(shifts)
                        good += 1
                    else:
                        assert len(law) < 1 << j
                        bad += 1
    print(f"Toeplitz projections: {toeplitz}, onto cosets: {good}, failed ranks: {bad}")


def mul(a, b):
    # F_16 with modulus x^4 + x + 1.
    x = 0
    while b:
        if b & 1:
            x ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return x


def parity_bias():
    # Check every nonempty parity of the first two bits at up to three
    # arguments against the root bound in equation (4).
    values = {}
    for b in range(16):
        row = []
        for x, y in product(range(16), repeat=2):
            xb = mul(x, b)
            row.append(mul(y, 1 ^ xb ^ mul(xb, xb)) & 3)
        for mask in range(1, 4):
            values[b, mask] = sum(((v & mask).bit_count() & 1) << i
                                  for i, v in enumerate(row))
    checks = worst = 0
    for size in (1, 2, 3):
        for inputs in combinations(range(16), size):
            for masks_used in product(range(1, 4), repeat=size):
                col = 0
                for b, mask in zip(inputs, masks_used):
                    col ^= values[b, mask]
                bias = abs(256 - 2*col.bit_count())
                assert bias <= 2 * 16
                worst = max(worst, bias)
                checks += 1
    print(f"Joint parities: {checks}, largest bias: {Fraction(worst, 256)}")


if __name__ == "__main__":
    attack()
    permutations()
    late_switch()
    list_properties()
    rank_and_cosets()
    parity_bias()
