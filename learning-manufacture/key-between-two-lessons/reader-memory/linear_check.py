"""Experimental fixed 352-bit check. Synthetic data only, no random challenge.

The 208-bit correction residue stays unchanged. Append 11 odd evaluations
and one parity bit. This is a linear code check, not an authenticator.
"""
from functools import lru_cache
from random import Random

from pinned import bounds, setup


@lru_cache(maxsize=2)
def columns(link):
    """Public contribution of a single one at each input position."""
    out = []
    rem = 1
    for i in range(link.N):
        v = rem | (1 << 351)
        for k, j in enumerate(range(33, 54, 2)):
            v |= link.E[(i*j) % link.ORDER] << (208+13*k)
        out.append(v)
        rem <<= 1
        if rem >> 208:
            rem ^= link.G
    return tuple(out)


def helper(link, x):
    return link.xor_all(columns(link)[i] for i in link.positions(x))


def direct(link, x):
    """Independent Horner evaluation for checking the streamed helper."""
    v = link.rem(x) | ((x.bit_count() & 1) << 351)
    for k, j in enumerate(range(33, 54, 2)):
        acc = 0
        for bit in bin(x)[2:]:
            acc = link.mul(acc, link.E[j]) ^ int(bit)
        v |= acc << (208+13*k)
    return v


def locate(link, difference, missing):
    """Return a discrepancy relative to the zero-filled received word."""
    link.need(0 <= difference < 1 << 352, "check size")
    residue = difference & ((1 << 208)-1)
    delta = link.correct(0, missing, residue)
    link.need(missing.bit_count()+2*(delta & ~missing).bit_count() <= 32, "radius")
    link.need(helper(link, delta) == difference, "extra checks")
    return delta


def pattern(n, erasures, errors, rnd):
    positions = rnd.sample(range(n), erasures+errors)
    return (sum(1 << i for i in positions[:erasures]),
            sum(1 << i for i in positions[erasures:]))


def test(case):
    link, _ = setup(case)
    rnd = Random(6479+case.n)
    assert case.n < link.ORDER == 8191
    assert link.G.bit_length() == 209 and link.evaluations(link.G) == [0]*32
    # In characteristic two, an even root follows from the root at half its index.
    roots = set(range(1, 33)) | set(range(33, 54, 2))
    for j in range(1, 55):
        if j % 2 == 0 and j//2 in roots:
            roots.add(j)
    assert roots == set(range(1, 55))
    assert 208+11*13+1 == 352 and (79+32)//2 == 55
    assert all(2*f+s <= 32 or f+(32-s)//2+s < 56
               for s in range(33) for f in range(40) if s+2*f <= 79)
    for x in (0, 1, 1 << (case.n-1), (1 << case.n)-1, rnd.getrandbits(case.n)):
        assert direct(link, x) == helper(link, x)
    recovered = rejected = 0
    for cost in range(80):
        # All 17 shapes at the boundary. One deterministic shape at other costs.
        shapes = range(0, 33, 2) if cost == 32 else (
            cost % 2 + 2*rnd.randrange((min(cost, 32) - cost % 2)//2+1),)
        for s in shapes:
            f = (cost-s)//2
            missing, flips = pattern(case.n, s, f, rnd)
            x = rnd.getrandbits(case.n)
            y = (x ^ flips) & ~missing
            a = helper(link, x) ^ helper(link, y)
            assert a == helper(link, x ^ y)
            try:
                delta = locate(link, a, missing)
            except link.Abort:
                assert cost > 32
                rejected += 1
            else:
                assert cost <= 32 and x == y ^ delta
                recovered += 1
    assert (recovered, rejected) == (49, 47)
    print(f"PASS  n={case.n}, 54 consecutive roots and parity, 5 direct helper comparisons")
    print(f"PASS  {recovered} in-radius corrections, {rejected} rejections at costs 33 through 79")


if __name__ == "__main__":
    for c in (bounds.SHORT, bounds.LONG):
        test(c)
