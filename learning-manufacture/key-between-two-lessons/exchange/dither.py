"""Offline agreement, finite exposure certificate and dither budget checks."""
from collections import Counter
import csv
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, log2
from pathlib import Path
import sys
from budget import length_mass, systematic, take
from inputs import DRAWS, MAXIMUM, SPLITS, RUNS, stimulus
from agreement import rank
from limits import row

M, T = 256, 9


def mass_test():
    # The two current alphabets overlap in four of five levels. Count the
    # ordered early/late amplitudes for both possible orientations.
    one = range(115, 124, 2)
    two = range(117, 126, 2)
    a, b = Counter(product(one, two)), Counter(product(two, one))
    assert sum(a.values()) == sum(b.values()) == 25
    assert sum((a & b).values()) == 16
    # Alternatively, equal continuous voltage ranges with 2% conductance skew.
    ratio = F(102, 100)
    assert (126-114*ratio)**2/(12**2*ratio) > F(16, 25)
    r = SPLITS
    # Multiply the probability of a bad seed/exposure set by 1/Pr(success).
    num = sum(comb(r, j)*16**j*34**(r-j) for j in range(T+1)) << (M+128)
    den = 50**r*((1 << 128)-1)
    assert num << 130 < den
    print(f"Common mass >= 16/25, {T} extra labels, distance exponent "
          f"{log2(den)-log2(num):.6f}")


def radix_bound(n):
    base = 10**MAXIMUM
    bad = 0
    for q in row(n):
        bad = 3*bad + q % base
    tail = sum(comb(MAXIMUM, k) for k in range(SPLITS))
    bits = 4*n+MAXIMUM
    return (1 << bits)-(4**n-bad)**2*((1 << MAXIMUM)-tail), bits


def decimal(word, n, k):
    i, size = rank(word, n)
    if i >= size-size % (10**k):
        return None
    return i % (10**k)


def availability():
    # Binary strings when amplitude randomization is provided separately.
    hist = length_mass(DRAWS, 192)
    ready = sum(hist[SPLITS:])
    num, ways = 0, 1
    for k in range(SPLITS, MAXIMUM+1):
        num = 2*num+ways*ready**2
        ready -= hist[k]
        ways = ways*k//(k+1-SPLITS)
    bits = 384+MAXIMUM
    assert ((1 << bits)-num) << 128 < 1 << bits
    assert (sum(comb(MAXIMUM-1, j) for j in range(SPLITS)) << 128) > 1 << (MAXIMUM-1)
    assert (((1 << bits)-num)**100 << 12803) < 1 << (100*bits)
    print(f"Separate amplitude randomness, {DRAWS} draws, {MAXIMUM} calls, "
          "abort exponent at least 128.03")
    # Independent digits 0..9 supply both a command and a five-level choice.
    small = Counter()
    for x in range(1 << 10):
        value = decimal(x, 10, 2)
        if value is not None:
            small[x.bit_count(), value] += 1
    for j in range(11):
        assert all(small[j, v] == comb(10, j)//100 for v in range(100))
    for n in (10323, 10324):
        bad, bits = radix_bound(n)
        assert (bad << 128 < 1 << bits) == (n == 10324)
        print(f"Ten-symbol schedule, {n} draws, {MAXIMUM} calls, "
              f"abort exponent {bits-log2(bad):.6f}")


def rows(seed, n, m):
    # Derive the matrix directly from the map used by both endpoints.
    out = [0]*m
    for i in range(n):
        column = systematic(1 << i, seed, n, m)
        for j in range(m):
            out[j] |= ((column >> j) & 1) << i
    return out


def pivot(matrix, order):
    """Eliminate rows on a selected information set of columns."""
    reduced = matrix.copy()
    chosen = []
    for i in order:
        k = len(chosen)
        j = next((h for h in range(k, len(reduced)) if (reduced[h] >> i) & 1), None)
        if j is None:
            continue
        reduced[k], reduced[j] = reduced[j], reduced[k]
        for h in range(len(reduced)):
            if h != k and (reduced[h] >> i) & 1:
                reduced[h] ^= reduced[k]
        chosen.append(i)
        if len(chosen) == len(reduced):
            break
    assert len(chosen) == len(reduced)
    bits = sum(1 << i for i in chosen)
    assert all(v & bits == 1 << i for v, i in zip(reduced, chosen, strict=True))
    return set(chosen), reduced


def certify(seed, private):
    """Specific transcript. Every nonzero row sum on these columns weighs >= 10."""
    matrix = rows(seed, SPLITS, M)
    # The order selects a convenient certificate. It never changes the map.
    order = sorted(private, key=lambda j: 2*j % (SPLITS+1))
    first = pivot(matrix, order)
    second = pivot(matrix, [j for j in order if j not in first[0]])
    assert not first[0] & second[0]
    for chosen, reduced in (first, second):
        rest = [j for j in order if j not in chosen]
        # All one- and two-row sums are checked directly.
        keep = sum(1 << j for j in order)
        words = [0]+[v & keep for v in reduced]
        assert min((a ^ b).bit_count() for a, b in combinations(words, 2)) >= 10
        # A sum of three or four rows hits all seven disjoint blocks.
        for h in range(7):
            part = sum(1 << j for j in rest[h::7])
            projected = [v & part for v in words]
            differences = {a ^ b for a, b in combinations(projected, 2)}
            assert 0 not in differences and len(differences) == comb(M+1, 2)
    print(f"PASS  {len(order)} ambiguous splits, two disjoint bases, seven blocks each")


def tiny_bound():
    # Enumerate all seeds and all flagged sets. Test the volume argument
    # before averaging over the independent flag distribution.
    n, m, extra = 7, 2, 1
    matrices = [rows(d, n, m) for d in range(1 << (n-1))]
    total = 0
    for e in range(1 << n):
        k = e.bit_count()
        bad = sum(min((u & ~e).bit_count() for u in (a, b, a ^ b)) <= extra
                  for a, b in matrices)
        assert bad << n <= len(matrices)*(1+n-k) << (m+k)
        total += bad*9**k*16**(n-k)
    assert total << n <= len(matrices)*(34**n+n*16*34**(n-1)) << m
    print("PASS  Small matrix bound over every seed and exposure set")


def measurements(folder):
    with (folder/"shared.csv").open(newline="") as stream:
        measured = list(csv.DictReader(stream))
    where = {}
    margins, read, logic = [], [], []
    for v in measured:
        tag = v["mode"], int(v["seed"]), int(v["gap_100ns"]), int(v["label"])
        assert tag not in where
        label = tag[-1]
        where[tag] = int(v["count"])
        assert int(v["ones"]) == (where[tag] if label in (1, 2) else 0)
        low, high = float(v["low_V"]), float(v["high_V"])
        assert -.01 < low <= high < 1.81
        margins.append(low-.90 if label == 0 else .30-high if label == 3
                       else min(low-.30, .90-high))
        read.append(float(v["read_V"]))
        logic.append(float(v["logic_V"]))
        assert -.01 < float(v["reset_V"]) < .1
    expected = Counter((mode, seed, gap, v) for mode, seed in RUNS
                       for v, gap, _, _ in stimulus(mode))
    assert where == expected
    assert min(margins) > 0 and min(read) > 0 and min(logic) > 0
    print(f"Common input, {sum(where.values())} decisions, minimum window clearance "
          f"{min(margins):.5f} V, logic {min(logic):.5f} V, read {min(read):.5f} V")


def replay(folder):
    plan = stimulus("session")
    flags = "".join((folder/"flags.txt").read_text().split())
    assert len(flags) == len(plan) and set(flags) == {"0", "1"}
    split = int(flags[::-1], 2)
    own = [sum(((v >> i) & 1) << j for j, (v, *_) in enumerate(plan)) for i in (0, 1)]
    assert split == own[0] ^ own[1] and split.bit_count() >= SPLITS
    seed = split % (1 << (SPLITS-1))
    # Separate functions of one local tape and the public record.
    x = take(own[0], split, SPLITS)
    y = take(own[1] ^ split, split, SPLITS)
    assert x == y and systematic(x, seed, SPLITS, M) == systematic(y, seed, SPLITS, M)
    print(f"PASS  All {len(flags)} archived decisions, {split.bit_count()} splits, "
          f"two {M}-bit endpoint results agree")
    selected = [z for z, bit in zip(plan, flags, strict=True) if bit == "1"][:SPLITS]
    private = [i for i, (_, _, a, b) in enumerate(selected)
               if a in range(117, 124, 2) and b in range(117, 124, 2)]
    certify(seed, private)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
    mass_test()
    tiny_bound()
    availability()
    measurements(root)
    replay(root)
