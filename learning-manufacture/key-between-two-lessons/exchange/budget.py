"""Exact interval checks for reserving a late seed from two independent fair strings."""
from collections import Counter
from itertools import product
from math import comb, log2
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"one-sample"))
from visible import fair, systematic, take

R, WIDTH, CAP, DRAWS = 1024, 256, 2735, 4143
PRECISION = 192


def capacity(left, right, r):
    # Every physical call consumes one bit on both sides. The r-1 seed
    # bits can be split arbitrarily across the two unused suffixes.
    return max(0, min(left, right, (left+right-r+1)//2))


def reserve(lengths, r, cap):
    left, right = lengths
    k = min(cap, capacity(left, right, r))
    if k < r:
        return None
    a = min(left-k, r-1)
    b = r-1-a
    assert 0 <= a <= left-k and 0 <= b <= right-k
    return k, a, b


def suffix(word, k, length):
    return (word >> k) % (1 << length)


def local(word, second, flags, seed):
    # A uses its own split values. B complements its own at split positions.
    if flags.bit_count() < R:
        return None
    x = take(word ^ flags if second else word, flags, R)
    return systematic(x, seed, R, WIDTH)


def length_mass(n, precision):
    """Lower counts in units of 2^-precision. Every pair (weight, block)
    rounds down separately. A type has one block per set bit in its size.
    """
    hist = [0]*(n+1)
    size, weight = 1, 3**n
    for j in range(n+1):
        # Skip contributions that will round to zero.
        skip = max(0, 2*n-precision-weight.bit_length()+1)
        high = size >> skip
        while high:
            bit = high & -high
            k = bit.bit_length()-1+skip
            shift = 2*n-precision-k
            hist[k] += weight >> shift if shift >= 0 else weight << -shift
            high -= bit
        size = size*(n-j)//(j+1)
        weight //= 3
    assert 0 <= (1 << precision)-sum(hist) < (n+1)**2
    return hist


def capacities(hist, r):
    nonzero = [(j, w) for j, w in enumerate(hist) if j >= r and w]
    result = [0]*len(hist)
    for j, (b, y) in enumerate(nonzero):
        for a, x in nonzero[:j+1]:
            k = capacity(a, b, r)
            if k >= r:
                result[k] += (x*y) << int(a != b)
    return result


def abort_intervals(n, r, precision=PRECISION):
    """At cap k return lower and upper abort numerators over 2^(2*precision+k)."""
    hist = length_mass(n, precision)
    lost = (1 << (2*precision))-sum(hist)**2
    masses = capacities(hist, r)
    ready = sum(masses)
    success, ways = 0, 1
    for k in range(r, n+1):
        # The rth split first occurs at k with probability ways/2^k.
        success = 2*success+ways*ready
        ready -= masses[k]
        ways = ways*k//(k+1-r)
        bits = 2*precision+k
        bad = (1 << bits)-success
        yield k, (max(0, bad-(lost << k)), bad, bits)
    assert ready == 0


def check_bounds():
    for n in (DRAWS-1, DRAWS):
        table = dict(abort_intervals(n, R))
        for k in ([n] if n < DRAWS else [CAP-1, CAP]):
            low, high, bits = table[k]
            assert ((high-low) << 165) < 1 << bits
            if (n, k) == (DRAWS, CAP):
                assert high << 128 < 1 << bits
            else:
                assert low << 128 > 1 << bits
            assert round(bits-log2(low), 6) == round(bits-log2(high), 6)
            print(f"Draws {n}, cap {k}, abort exponent {bits-log2(high):.6f}")


def check_small():
    for n in range(2, 8):
        tapes = [fair(w, n) for w in range(1 << n)]
        exact = Counter()
        for w, (size, _) in enumerate(tapes):
            exact[size] += 3**(n-w.bit_count())
        assert length_mass(n, 2*n) == [exact[j] for j in range(n+1)]
        for r in range(1, n+1):
            # Directly enumerate both local tapes once for every target.
            counts = Counter()
            for u, v in product(range(1 << n), repeat=2):
                (a, x), (b, y) = tapes[u], tapes[v]
                k = max([i for i in range(min(a, b)+1) if a+b-2*i >= r-1], default=0)
                assert capacity(a, b, r) == k
                positions = [i+1 for i in range(k) if (x ^ y) >> i & 1]
                if len(positions) >= r:
                    counts[positions[r-1]] += 3**(n-u.bit_count()+v.bit_count())
            rounded = dict(abort_intervals(n, r, 4))
            for k, (lo, hi, bits) in abort_intervals(n, r, 2*n):
                bad = 16**n-sum(counts[i] for i in range(r, k+1))
                assert lo == hi == bad << k
                a, b, width = rounded[k]
                assert a << (4*n) <= bad << width <= b << (4*n)
    print("PASS  Small tapes, both source biases, exact and rounded availability")


def check_readers():
    rnd = Random(69003)
    for i in range(12):
        # Synthetic public test inputs only. No output word is saved.
        raw = [rnd.getrandbits(DRAWS) & rnd.getrandbits(DRAWS) for _ in range(2)]
        if i % 2:
            raw[1] ^= (1 << DRAWS)-1
        (a, x), (b, y) = (fair(w, DRAWS) for w in raw)
        k, left, right = reserve((a, b), R, CAP)
        mask = (1 << k)-1
        flags = (x ^ y) & mask
        assert flags.bit_count() >= R
        # Release only after the acquisition record closes.
        d = suffix(x, k, left) | (suffix(y, k, right) << left)
        u = local(x & mask, False, flags, d)
        v = local(y & mask, True, flags, d)
        assert u is not None and u == v
    assert reserve((R, 2*R-1), R, CAP) == (R, 0, R-1)
    assert reserve((2*R-1, R), R, CAP) == (R, R-1, 0)
    assert reserve((R, 2*R-2), R, CAP) is None
    assert local(0, False, (1 << (R-1))-1, 0) is None
    print("PASS  Twelve two-reader replays, both extreme seed allocations and aborts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_small()
    check_readers()
    check_bounds()
