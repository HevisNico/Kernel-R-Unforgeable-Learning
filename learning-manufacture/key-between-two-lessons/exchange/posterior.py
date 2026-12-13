"""Exact small checks for the whole-record observation bound."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, log2
from budget import R, WIDTH, systematic


def clipped(masses):
    """Probability tree with posterior bit probabilities clipped to [1/5, 4/5]."""
    if len(masses) == 1:
        return [F(1)]
    h = len(masses)//2
    left, right = masses[:h], masses[h:]
    rate = F(sum(left), sum(masses)) if sum(masses) else F(1, 2)
    p = max(F(1, 5), min(F(4, 5), rate))
    return [p*v for v in clipped(left)]+[(1-p)*v for v in clipped(right)]


def tree_test():
    r = 3
    size = 1 << r
    tight = False
    for table in range(1 << size):
        # Every three-input Boolean record, deterministic or randomized.
        for noise in (0, 1, 2):
            channel = [noise if (table >> x) & 1 else 10-noise for x in range(size)]
            tv = excess = F(0)
            for record in (channel, [10-v for v in channel]):
                marginal = sum(record)
                q = clipped(record)
                assert sum(q) == 1 and sum(v*v for v in q) <= F(17, 25)**r
                tv += sum(abs(v-marginal*u) for v, u in zip(record, q, strict=True))/2
                excess += sum(max(0, v-4*record[x ^ (1 << j)])
                              for x, v in enumerate(record) for j in range(r))
            # Both sides have the same denominator 10*size.
            assert 5*tv <= excess
            tight |= 5*tv == excess > 0
    assert tight
    print("PASS  All 256 binary records on three bits at three noise levels, clipping bound")


def query_test():
    # For each seed, optimize two distinct queries. The second may depend
    # on the answer to the first. Compare with the exact quadratic bound.
    r, m = 8, 2
    words = range(1 << r)
    seeds = 1 << (r-1)
    total = 0
    for seed in range(seeds):
        image = [systematic(x, seed, r, m) for x in words]
        best = [[0, 0] for _ in range(r)]
        for i, j in combinations(range(r), 2):
            rows = [[0]*(1 << m) for _ in range(4)]
            for x, key in enumerate(image):
                rows[((x >> i) & 1)+2*((x >> j) & 1)][key] += 1
            deviations = [sum(abs(v-(1 << (r-2-m))) for v in row) for row in rows]
            for b in range(2):
                best[i][b] = max(best[i][b], deviations[b]+deviations[b+2])
                best[j][b] = max(best[j][b], deviations[2*b]+deviations[2*b+1])
        total += max(map(sum, best))
    actual = F(total, 2*seeds*(1 << r))
    bound_squared = F((1 << (m+2))*comb(r, 2), 4*(1 << r))
    assert 0 < actual**2 <= bound_squared < 1
    print(f"PASS  All {seeds} small seeds and two adaptive queries, distance {actual}")


def early_test():
    # If acquisition can use the seed, a randomized output coordinate can
    # satisfy the ratio limit while remaining correlated with the result.
    r, m = 5, 2
    total, excess = 0, 0
    for seed in range(1 << (r-1)):
        bins = [[0]*(1 << m) for _ in range(2)]
        image = [systematic(x, seed, r, m) for x in range(1 << r)]
        for b in range(2):
            weights = [4 if k & 1 == b else 1 for k in image]
            for x, k in enumerate(image):
                bins[b][k] += weights[x]
                excess += sum(max(0, weights[x]-4*weights[x ^ (1 << j)]) for j in range(r))
            total += sum(abs(v*(1 << m)-sum(bins[b])) for v in bins[b])
    assert excess == 0 and F(total, 2*5*(1 << (2*r-1+m))) == F(3, 10)
    print("PASS  Seed-dependent record has zero excess and distance 3/10")


def certificate():
    # 0.69 < ln(2) < 0.70 from the positive atanh series and a geometric tail.
    partial = 2*(F(1, 3)+F(1, 81))
    assert F(69, 100) < partial < partial+2*F(1, 5*3**5)*F(9, 8) < F(7, 10)
    # Gaussian tail at shift 0.1. Use pi > 3 and the one-sided Mills bound.
    t = F(55, 4)
    assert (F(138, 100)-F(1, 200))*10 == t
    assert t*t*6 > 32**2 and t*t/2 > 135*F(7, 10)
    # If the mean excess at ratio four is <= 2^-140, the TV penalty
    # from clipping and restoring the actual view is <= (1/5)*2^-129.
    penalty = F(2*R, 5 << 140)
    assert penalty*(1 << 129) == F(1, 5)
    for count in (0, 3, 6):
        square = ((1 << (WIDTH+count))*comb(R, count)*F(17, 25)**R)/4
        assert square < (F(1, 1 << 129)-penalty)**2
        exponent = (log2(square.denominator)-log2(square.numerator))/2
        print(f"Extra labels {count}, hashing exponent {exponent:.6f}")
    print("PASS  Whole-record distance below 2^-129 including six adaptive labels")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tree_test()
    query_test()
    early_test()
    certificate()
