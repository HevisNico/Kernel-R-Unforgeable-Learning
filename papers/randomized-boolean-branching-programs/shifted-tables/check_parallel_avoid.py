"""Finite checks for Parallel queries for a dense circuit. Python 3.10+.

The small simulation uses all linear forms on F_4^3 with fixed offsets,
exact integer weights and exact population quantiles. It enumerates the
64 messages to test the logic. It is not the large-parameter circuit
compiler or a polynomial-time algorithm for unrestricted inputs.
"""

from itertools import combinations, product
from math import comb
from random import Random


def histograms(n, k):
    """Nonnegative counts totalling n on k ordered labels."""
    for cuts in combinations(range(n+k-1), k-1):
        stops = (-1,) + cuts + (n+k-1,)
        yield tuple(b-a-1 for a, b in zip(stops, stops[1:]))


def quantiles(counts, w):
    assert sum(counts) > 0
    total, j, acc = sum(counts), 1, 0
    selected = []
    for value, count in enumerate(counts):
        acc += count
        while j <= w and (w+1)*acc >= j*total:
            selected.append(value)
            j += 1
    assert len(selected) == w
    return selected


def test_intervals():
    tested = allowed = margins = 0
    for w in range(1, 4):
        for n in range(1, 10):
            for counts in histograms(n, 1 << w):
                labels = quantiles(counts, w)
                # Bit j of the simulated answer differs from bit j of
                # the j-th quantile. The choice of bit order is immaterial.
                word = sum((1 ^ ((v >> j) & 1)) << j for j, v in enumerate(labels))
                assert counts[word]*(w+1) <= n
                tested += 1
                lo = 0
                for c in counts:
                    if 4*c*(w+1) > 5*n:  # slack 1/4
                        assert any(min(j*n-lo*(w+1), (lo+c)*(w+1)-j*n)*8 >= n
                                   for j in range(1, w+1))
                        margins += 1
                    lo += c
    # Longer replies, all admissible tuples including all tie conventions
    # under the lower order statistic.
    for counts in histograms(4, 16):
        a, b = quantiles(counts, 2)
        for i, j in product(range(4), repeat=2):
            if i != a//4 and j != b % 4:
                assert 3*counts[4*i+j] <= 4
                allowed += 1
    print("Histograms, interior margins, admissible reply pairs:", tested, margins, allowed)


def test_sampling():
    """Compute the worst exact binomial tail sum on a small grid."""
    draws, denominator, w = 256, 12, 3
    scale = denominator**draws
    worst = checks = 0
    for lo, hi in combinations(range(denominator+1), 2):
        for j in range(1, w+1):
            if min(3*j-lo, hi-3*j) < 1:
                continue
            rank = draws*j//(w+1)
            # Too many strictly below, or too few at or below.
            bad = sum(comb(draws, t) * lo**t * (denominator-lo)**(draws-t)
                      for t in range(rank, draws+1))
            bad += sum(comb(draws, t) * hi**t * (denominator-hi)**(draws-t)
                       for t in range(rank))
            assert 20*bad < scale
            worst = max(worst, bad)
            checks += 1
    print("Exact rank tails, worst failure in millionths (rounded up):",
          checks, (10**6*worst+scale-1)//scale)


def multiply(a, b, order):
    """F_4 or F_16 in a polynomial basis."""
    modulus = {4: 0b111, 16: 0b10011}[order]
    x = 0
    while b:
        if b & 1:
            x ^= a
        b >>= 1
        a <<= 1
        if a >= order:
            a ^= modulus
    return x


def dot(y, z):
    return (multiply(y & 3, z & 3, 4)
            ^ multiply((y >> 2) & 3, (z >> 2) & 3, 4)
            ^ multiply(y >> 4, z >> 4, 4))


def code(offset):
    words = [tuple(dot(y, z) ^ offset[z] for z in range(64)) for y in range(64)]
    for left, right in combinations(words, 2):
        assert sum(a == b for a, b in zip(left, right)) == 16
    return words


def weights(gaps):
    """gaps[v][y] is 256 times the signed bias with suffix v.

    For this exact orthogonal code and four labels the sum of squared
    biases is at most 3/4. Use squared biases as masses, filling at zero.
    """
    assert all(4*sum(x*x for x in row) <= 3*256**2 for row in gaps)
    law = [sum(x*x for x in col) for col in zip(*gaps)]
    law[0] += len(gaps)*256**2 - sum(law)
    return law


def choose(law, width):
    """Exact conditional ranks on chunks of width one or two."""
    rounds = 6//width
    offset, live = 0, law
    total = sum(law)
    for _ in range(rounds):
        if not sum(live):
            break
        block = len(live) >> width
        projected = [sum(live[i:i+block]) for i in range(0, len(live), block)]
        labels = quantiles(projected, width)
        reply = sum((1 ^ ((v >> j) & 1)) << j for j, v in enumerate(labels))
        assert projected[reply]*(width+1) <= sum(live)
        offset += reply*block
        live = live[reply*block:(reply+1)*block]
    assert law[offset]*(width+1)**rounds <= total
    return offset


def sign_sums(grid):
    """All signed sums of four Boolean indicators using subset recurrence."""
    rows = [[0]*64]
    for col in grid:
        rows.extend([[a+b for a, b in zip(row, col)] for row in rows.copy()])
    return rows


def test_all_circuits():
    rng = Random(144)
    first, second = [code([rng.randrange(4) for _ in range(64)]) for _ in range(2)]
    # For each suffix, the current block is the first pair of input bits.
    initial = sign_sums([[4*row.count(a)-64 for row in first] for a in range(4)])
    second_cache = {}
    for width in (1, 2):
        yes = empty = max_gap = 0
        first_words, second_words = set(), set()
        for truth in range(1 << 16):
            by_suffix = [sum(((truth >> (4*a+v)) & 1) << a for a in range(4))
                         for v in range(4)]
            gaps = [initial[pattern] for pattern in by_suffix]
            i = choose(weights(gaps), width)
            first_words.add(i)
            if i not in second_cache:
                # For each seed z the same z drives both replacements.
                grid = []
                for a, b in product(range(4), repeat=2):
                    grid.append([sum(4*(row[z] == b)-1 for z in range(64)
                                     if first[i][z] == a) for row in second])
                # Keep small tables for the four possible values of a.
                second_cache[i] = [sign_sums(grid[4*a:4*a+4]) for a in range(4)]
            rows = [table[(truth >> (4*a)) & 15]
                    for a, table in enumerate(second_cache[i])]
            last = [sum(values) for values in zip(*rows)]
            j = choose(weights([last]), width)
            second_words.add(j)
            candidates = [(a << 2) | b for a, b in zip(first[i], second[j])]
            hits = sum((truth >> x) & 1 for x in candidates)
            diff = 16*hits-truth.bit_count()*64
            assert diff == sum(g[i] for g in gaps)+4*last[j]
            assert diff*diff*(width+1)**(6//width) <= 4*1024**2
            max_gap = max(max_gap, abs(diff))
            if truth.bit_count() >= 8:
                assert hits > 0
                yes += 1
            if truth == 0:
                assert hits == 0
                empty += 1
        print("Width", width, "truth tables, dense, empty, max error / 1024:",
              1 << 16, yes, empty, max_gap)
        assert len(first_words) > 1 and len(second_words) > 1


def test_errors():
    checked = choices = 0
    for w in range(1, 7):
        for errors in range(w):
            ell = w//(errors+1)
            for forbidden in product(range(ell+2), repeat=w):
                invalid = [forbidden.count(j) for j in range(ell+1)]
                assert min(invalid) <= errors
                choices += 1
            if w > 4:
                continue
            for n in range(1, 5):
                for hist in histograms(n, 1 << w):
                    ranks = quantiles(hist, ell)
                    for x, mass in enumerate(hist):
                        if (ell+1)*mass <= n:
                            continue
                        losses = 0
                        for j, r in enumerate(ranks):
                            for i in range(j*(errors+1), (j+1)*(errors+1)):
                                losses += (x >> i) & 1 == (r >> i) & 1
                        assert losses > errors
                        checked += 1
    print("Error budgets, tuple patterns, ruled-out heavy atoms:", choices, checked)


def test_branching():
    cases = 0
    for w in range(1, 6):
        for forbidden in product(range(w+2), repeat=w):
            # w+1 also encodes a forbidden word outside the tested list.
            assert any(all(j != v for v in forbidden) for j in range(w+1))
            cases += 1
        # With just w designated rows, forbid the j-th row at coordinate j.
        rows = [tuple((3*i+2*j) % (w+1) for i in range(w)) for j in range(w)]
        exclusions = [rows[j][j] for j in range(w)]
        assert all(any(a == b for a, b in zip(row, exclusions)) for row in rows)
    print("Parallel batches with at most one exclusion per question:", cases)


def test_lines():
    """Exhaustively list quadratics on a tiny line and check anchors."""
    field = range(16)
    mul = [[multiply(a, b, 16) for b in field] for a in field]
    polys = [tuple(a ^ mul[b][x] ^ mul[c][mul[x][x]] for x in field)
             for a, b, c in product(field, repeat=3)]
    rng = Random(197)
    tested = collisions = 0
    for _ in range(32):
        f, g = rng.sample(polys, 2)
        lists = [{a, b} for a, b in zip(f, g)]
        # Seven or more agreements suffice here. A third quadratic
        # can have at most four matches to these two codewords.
        recovered = [h for h in polys if sum(a in row for a, row in zip(h, lists)) >= 7]
        assert set(recovered) == {f, g}
        assert sum(a == b for a, b in zip(f, g)) <= 2
        for anchor in field:
            candidates = [h for h in recovered if h[anchor] == f[anchor]]
            assert f in candidates
            collisions += len(candidates) > 1
            tested += 1
        damaged = list(f)
        for i in rng.sample(list(field), 3):
            damaged[i] ^= 1
        choices = [h for h in polys if sum(a != b for a, b in zip(h, damaged)) <= 3]
        assert choices == [f]
    print("Line anchors, ambiguous, unique corrections:", tested, collisions, 32)


def test_weighted_sampler():
    """Test dyadic sampling from a biased, nonorthogonal code."""
    # The code repeats the all-zero row of the dot product table.
    rng = Random(291)
    trials = recovered = 0
    for _ in range(48):
        gaps = []
        for v in range(4):
            scores = [[rng.randrange(2) for _ in range(4)] for _ in range(64)]
            rows = []
            for y in range(64):
                val = sum(4*row[dot(y, z)] - sum(row) for z, row in enumerate(scores))
                # One common seed added to the 64 orthogonal ones.
                rows.append(val + 4*scores[0][0] - sum(scores[0]))
            gaps.append(rows)
        # With L=4 and exponents scaled by 260, the common off-diagonal
        # inner product is 3/260. Here we can directly test the weight
        # budget, including rows below the proof's sufficient gap.
        total = [0]*64
        for row in gaps:
            law = [x*x*(1 << 20)//(4*4*260*260) for x in row]
            assert sum(law) <= 1 << 20
            for y, t in enumerate(law):
                total[y] += t
        for y in range(64):
            bias = sum(row[y] for row in gaps)
            # Compare to the weaker bound at eta=1/16.
            if abs(bias)*16 >= 4*260:
                assert total[y]*16*4*16**2 >= 4*(1 << 20)
                recovered += 1
            trials += 1
    assert recovered
    print("Weighted sampler, messages, above threshold:", trials, recovered)


if __name__ == "__main__":
    test_intervals()
    test_sampling()
    test_branching()
    test_errors()
    test_lines()
    test_weighted_sampler()
    test_all_circuits()

