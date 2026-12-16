"""Independent finite checks for the simultaneous certificate in quantified.tex.

Python 3.10+ standard library. The test uses truth-table bit masks. It
constructs all nonempty flats by intersecting affine hyperplanes and finds
every separating point by subset dynamic programming on polynomial supports.
It never uses the row reduction or the flat generator in check_flats.py.
"""
from itertools import combinations_with_replacement
from math import comb

N = 4
LENGTH = 1 << N
ALL = (1 << LENGTH) - 1
X = range(LENGTH)


def word(predicate):
    return sum(1 << x for x in X if predicate(x))


def all_flats():
    flats = {ALL}
    for a in range(1, LENGTH):
        half = word(lambda x: (x & a).bit_count() & 1)
        flats.update([flat & side for flat in flats for side in (half, ALL ^ half)])
    flats.discard(0)
    return sorted(flats)


def volume(n, k):
    return sum(comb(n, j) for j in range(k + 1))


def separating_points(k):
    # All polynomials of degree at most k, represented by their supports.
    polys = [0]
    for t in X:
        if t.bit_count() <= k:
            mon = word(lambda x: x & t == t)
            polys.extend([p ^ mon for p in polys])
    assert len(set(polys)) == 1 << volume(N, k)
    # sep[s] is the union of supports of all q with support contained in s.
    sep = [0] * (1 << LENGTH)
    for p in polys:
        sep[p] = p
    for x in X:
        bit = 1 << x
        for start in range(bit, len(sep), 2 * bit):
            for s in range(start, start + bit):
                sep[s] |= sep[s ^ bit]
    return sep


def check():
    flats = all_flats()
    assert len(flats) == 307
    dims = {f: f.bit_count().bit_length() - 1 for f in flats}
    assert all(1 << dims[f] == f.bit_count() for f in flats)
    pairs = certified = nontrivial = 0
    for k in range(N):
        ball = word(lambda x: x.bit_count() <= k)
        sep = separating_points(k)
        assert all((allowed & outside) == outside for allowed, outside in enumerate(sep))
        for h in range(1, N - k + 1):
            bound = 1 << h
            small = {f: f if dims[f] < h + k else 0 for f in flats}
            cost = {f: volume(dims[f], k) if small[f] else 0 for f in flats}
            for a, b in combinations_with_replacement(flats, 2):
                allowed = ALL ^ (small[a] | small[b])
                safe = sep[allowed]
                # Count the common safe points on the ball, then test the
                # stronger property against both fibers on the WHOLE cube.
                assert (ball & safe).bit_count() >= volume(N, k) - cost[a] - cost[b]
                for f in (0, a, b, a ^ b):
                    for fiber in (f, ALL ^ f):
                        if fiber.bit_count() < bound:
                            assert not fiber & safe
                pairs += 1
                certified += (ball & safe).bit_count()
                nontrivial += bool(safe and (small[a] | small[b]))
    print(f"Nonempty affine flats on {N} bits: {len(flats)}")
    print(f"Unordered pairs with repetition, summed over (h,k): {pairs}")
    print(f"Cases with nonempty small union and a separator: {nontrivial}")
    print(f"Certified ball points, counted across all cases: {certified}")
    print("Every certified point passed both fiber tests for all four coefficient vectors.")
    n, m, h, k = 12, 5, 3, 3
    assert volume(n, k) == 299 and m * volume(h + k - 1, k) == 130
    assert all(2*m*volume(h+j-1, j) >= volume(n, j) for j in range(k))
    print("12-bit example: 299 queries, at most 130 exceptions, at least 169 common points.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
