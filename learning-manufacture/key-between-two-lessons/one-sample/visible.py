"""Two-reader synthetic checks with a public sum. No secret is printed or stored."""
from collections import Counter
from itertools import combinations, product
from math import comb, log2
from pathlib import Path
from random import Random
import sys

from agreement import rank
from limits import row

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"rejected-trials"))
from link import systematic, take

# Ten independent affine evaluations at 0 and the nine unit vectors.
# The additional 256 evaluation points start with 3.
POINTS = [0] + [1 << i for i in range(9)]
POINTS += [z for z in range(512) if z.bit_count() >= 2][:256]


def fair(word, n):
    """Fixed-weight rank, in consecutive blocks of descending powers of two."""
    i, q = rank(word, n)
    while q:
        width = q.bit_length()-1
        if i < 1 << width:
            return width, i
        q -= 1 << width
        i -= 1 << width
    raise AssertionError("Rank outside type")


def affine(z):
    """Coefficients of the value at z in terms of the first ten evaluations."""
    return (z << 1) | (1 ^ (z.bit_count() & 1))


def protect(word):
    assert 0 <= word < 1 << 266
    correction = sum(((word & affine(z)).bit_count() & 1) << i
                     for i, z in enumerate(POINTS[10:]))
    return (word >> 10) ^ correction


def local(own, second, mask, r):
    """Each endpoint uses its own fair string and the public split positions."""
    if mask.bit_count() < r:
        return None
    x = take(own ^ mask if second else own, mask, r)
    if r == 266:
        return protect(x)
    assert r == 1024
    return systematic(x, mask % (1 << (r-1)), r, 256)


def length_counts(n, r):
    """Numerators over 4^n for lengths at least k, r <= k <= n."""
    bins = [0]*(n+1)
    # Combine weight j and n-j, whose type sizes are equal.
    left, right = 3**n, 1
    for j, q in enumerate(row(n)):
        if j*2 > n:
            break
        weight = left + (right if j*2 < n else 0)
        for k, bit in enumerate(reversed(format(q >> r, "b")), r):
            if bit == "1":
                bins[k] += weight
        left //= 3
        right *= 3
    total = 0
    for k in range(n, r-1, -1):
        total += bins[k] << k
        bins[k] = total
    return bins


def failures(n, r):
    """At cap k, abort numerator over 2^(4*n+k)."""
    a = length_counts(n, r)
    success, ways = 0, 1
    for k in range(r, n+1):
        success = 2*success + ways*a[k]**2
        yield k, (1 << (4*n+k))-success
        ways = ways*k//(k+1-r)


def sample_sizes():
    for r, fewest, cap, fair_min in [(266, 1329, 929, 922), (1024, 3639, 2739, 2725)]:
        for k in (fair_min-1, fair_min):
            q = sum(comb(k, j) for j in range(r))
            assert ((q << 128) < 1 << k) == (k == fair_min)
        for n in (fewest-1, fewest):
            bad = dict(failures(n, r))
            for k in ([n] if n < fewest else [cap-1, cap]):
                bits = 4*n+k
                assert (bad[k] << 128 < 1 << bits) == (n == fewest and k == cap)
                print(f"Sum visible  splits={r}  draws={n}  cap={k}  "
                      f"abort exponent {bits-log2(bad[k]):.6f}")


def test_counts():
    for n in range(1, 8):
        counts = Counter()
        for w in range(1 << n):
            length, x = fair(w, n)
            counts[w.bit_count(), length, x] += 1
        assert set(counts.values()) == {1}
        for j, length, _ in counts:
            assert all((j, length, u) in counts for u in range(1 << length))
        for r in range(1, n+1):
            via_lengths = length_counts(n, r)
            for k in range(r, n+1):
                assert via_lengths[k] == sum((q >> k << k)*3**(n-j)
                                             for j, q in enumerate(row(n)))
            # Independent enumeration of both tapes and their public split mask.
            good = [0]*(n+1)
            for x, y in product(range(1 << n), repeat=2):
                lx, a = fair(x, n)
                ly, b = fair(y, n)
                mask = (a ^ b) % (1 << min(lx, ly))
                if mask.bit_count() >= r:
                    for _ in range(r-1):
                        mask &= mask-1
                    good[(mask & -mask).bit_length()] += 3**(n-x.bit_count()+y.bit_count())
            for k, bad in failures(n, r):
                assert bad == (16**n-sum(good[:k+1])) << k
    print("PASS  Variable fair lengths and public split counts through seven draws")


def test_projection():
    cols = list(map(affine, POINTS))
    assert cols[:10] == [1 << j for j in range(10)]
    assert len(set(cols)) == len(cols) == 266
    assert all(c.bit_count() % 2 for c in cols)
    assert all(a ^ b ^ c for a, b, c in combinations(cols, 3))
    assert 257*2 > 2**9 and 257*2 <= 2**10
    # Every vector in a fiber expands the ten free bits by the same affine rule.
    for u in range(1024):
        word = sum(((u & c).bit_count() & 1) << j for j, c in enumerate(cols))
        assert protect(word) == 0
    four = (1 << 10) | 7
    full = (1 << 266)-1
    for word in [0, full] + [1 << j for j in range(266)]:
        assert (protect(word) & 1) == ((word & four).bit_count() & 1)
        # A globally swap-invariant record can still determine the result.
        relative = word ^ (full if word & 1 else 0)
        assert protect(word) == protect(word ^ full) == protect(relative)
    print(f"PASS  All {comb(266, 3)} triples independent, 1024 kernel words and four-label limit")


def test_mask():
    # Exhaustive small systematic map, every disclosed subset.
    n, m = 7, 3
    seeds = 1 << (n-1)
    losses = Counter()
    for d in range(seeds):
        images = [systematic(1 << j, d, n, m) for j in range(n)]
        # Supports of nonzero combinations of output rows.
        supports = [sum(((col & u).bit_count() & 1) << j for j, col in enumerate(images))
                    for u in range(1, 1 << m)]
        for seen in range(1 << n):
            values = Counter(systematic(x, d, n, m) for x in range(1 << n) if not x & seen)
            fails = len(values) < 1 << m
            assert len(set(values.values())) == 1
            assert fails == any(not (s & ~seen) for s in supports)
            losses[seen] += fails
    for seen in range(1 << n):
        assert (losses[seen] << n) <= (seeds << (m+seen.bit_count()))
    assert 0 < losses[1] < seeds
    # In a tiny example selecting successful runs changes the seed law.
    counts = Counter(mask & 3 for mask in range(16) if mask.bit_count() >= 3)
    assert counts == {1: 1, 2: 1, 3: 3}
    # The first r-1 replies are fair before conditioning on enough splits.
    # This bound pays for conditioning and for three arbitrary extra positions.
    r = 1024
    num = comb(r, 3)*3**r << (256+3+128)
    den = (4**r)*((1 << 128)-1)
    assert num << 138 < den
    print(f"PASS  Public seed, TV per step <= 1/2, three extra labels, "
          f"bound exponent {log2(den)-log2(num):.3f}")


def test_readers():
    rng = Random(69002)
    for n, cap, r in [(1329, 929, 266), (3639, 2739, 1024)]:
        for i in range(16):
            raw = [rng.getrandbits(n) & rng.getrandbits(n) for _ in range(2)]
            la, a = fair(raw[0], n)
            lb, b = fair(raw[1] ^ ((1 << n)-1), n)
            length = min(cap, la, lb)
            a, b = a % (1 << length), b % (1 << length)
            mask = a ^ b
            left, right = local(a, False, mask, r), local(b, True, mask, r)
            assert left is not None and left == right
        assert local(0, False, (1 << (r-1))-1, r) is None
        assert local(0, False, (1 << r)-1, r) == 0
    print("PASS  Two independent endpoint calculations for both public-sum protocols")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test_counts()
    test_projection()
    test_mask()
    test_readers()
    sample_sizes()
