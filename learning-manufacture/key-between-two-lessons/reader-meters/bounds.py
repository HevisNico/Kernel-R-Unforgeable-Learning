"""Finite bounds for the six-reader model. Comparisons use integers only."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


@dataclass(frozen=True)
class Case:
    blocks: int
    n: int                  # accepted bits retained
    low: int                # weight window [low, n-low]
    h: int                  # private collision exponent after screening
    b: int                  # upper exponent on the rank likelihood second moment
    sites: int              # count cutoff in a six-link pool
    shortage: int           # exponent for each part of the capacity estimate

    @property
    def k(self):
        return self.n + 143


SHORT = Case(20480, 6400, 2638, 6183, 10, 21100, 158)
LONG = Case(22528, 6912, 2816, 6662, 11, 23100, 180)


def K(r):
    return (r + 1)**2 / (4*r)


def privacy(c):
    # Expose minority positions on the private weight slice.
    kx, kv = K(Q(13, 10)), K(Q(103, 100))
    for w in (c.low, c.n//2):
        assert comb(c.n, w)*kx.denominator**w > kx.numerator**w << (c.h + 1)
    # Cauchy on the removed private strings. Squared renormalisation costs < 2.
    assert 65 - c.h - 1 < -8 and Q(16, 15)**2 < 2
    # Charge 1/2 per singleton and 3/4 per pair in the six-link pool.
    steps = 6*c.blocks//4
    assert kv.numerator**steps < kv.denominator**steps << c.b
    delta = Q(1, 2**160) + Q(1, 2**(c.k-65))
    assert 15**2 * 2**c.b * delta < Q(1, 2**140)
    p = 1 - Q(1, 2**70)
    print(f"  Private h={c.h}, rank exponent b={c.b}, public pass > 1 - 2^-70")
    options = ([(4864, 352, 330, 144), (4864, 0, 494, 156), (3456, 352, 494, 684)] if c == SHORT
               else [(4864, 352, 494, 219), (4864, 352, 539, 174)])
    for m, helper, meter, target in options:
        # The factor 15 includes the second comparison to the actual view.
        square = 15**2 * Q(2**(m+helper+2*meter+c.b), 2**c.h) / p**2
        assert Q(1, 2**(2*target+2)) <= square < Q(1, 2**(2*target))
        print(f"  Output {m//8} bytes, helper {helper:3}, bits per reader {meter}, key TV < 2^-{target}")
    if c == SHORT:
        # Two 494-bit channels consume too much for this particular bound.
        assert 4864 + 352 + 988 + c.b > c.h
    degree = (c.n-1)//144
    assert degree in (44, 47) and c.n < 8191 and c.k == 144 + c.n-1
    # Outside the radius only, conditional on fixed candidates before the challenge.
    assert (15**2 * degree << (c.b+118)) < 2**144 * p**2
    assert (15 * degree << 134) < 2**144 * p
    print(f"  Fingerprint degree {degree}, conditional error < 2^-59 (uniform < 2^-134)")


def lower(n, p, k, bits):
    """Pr[sum <= k] with every next conditional success probability >= p."""
    assert 0 < k < n*p
    a, b = p.numerator, p.denominator
    x = (n*a)**k * (n*(b-a))**(n-k)
    y = (b*k)**k * (b*(n-k))**(n-k)
    assert x << bits < y


def count_tail(c):
    # An IID submask of rejections has probability 317/512 per position.
    # Split into 1024-position segments. Resetting can only reduce the count.
    # Numerators for the PGF evaluated at t=91/100, denominator (51200)^i.
    a, b, d, f = 1, 0, 0, 0
    for _ in range(1024):
        a, b, d, f = (19500*(a+b+d+f), 317*(100*a+91*f), 31700*b, 317*91*d)
    chunks, rem = divmod(6*c.blocks, 1024)
    assert rem == 0
    # E[t^M] * t^(-cutoff) < 2^-shortage. Bound each segment from above
    # on a dyadic grid before raising to 'chunks' to keep integers small.
    den = 51200**1024
    num = (((a+b+d+f) << 256) + den-1)//den
    assert (num**chunks * 100**c.sites << c.shortage) < (91**c.sites << (256*chunks))


def sixth_root_up(p):
    """Return a dyadic upper bound on the positive sixth root."""
    scale = 2**48
    lo, hi = 0, scale
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**6 * p.denominator < p.numerator * scale**6:
            lo = mid
        else:
            hi = mid
    assert hi**6 * p.denominator >= p.numerator * scale**6
    return Q(hi, scale)


def type_tail(c):
    # Conditional one-site probabilities for the memory-1 test law.
    f = ((Q(193, 192), Q(63, 64)), (Q(63, 64), Q(67, 64)))
    q = Q(12, 125)
    for i in range(2):
        for j in range(2):
            z, o = 9*f[i][0]*f[0][j], f[i][1]*f[1][j]
            assert q <= o/(z+o) <= 1-q
    # Holder with exponent 7/6. Sum of p(word)^(7/6) <= z^M.
    z = q*sixth_root_up(q) + (1-q)*sixth_root_up(1-q)
    # Round up z^6 to an integer over 2^36 to reduce intermediate sizes.
    scale = 1 << 36
    a = z**6 * scale
    r = Q(-(-a.numerator//a.denominator), scale)
    assert r >= z**6
    m = c.sites
    # The upper bound on the seventh power decreases for all M >= m.
    assert Q(m+65, m+64)**96 * r < 1
    # For 24 singleton groups and 24 pair groups the type count <= (1+M/64)^96.
    assert (((m+64)**96 * r.numerator**m) << (c.k+160+7*c.shortage)
            < 64**96 * r.denominator**m)


def accepted_chain():
    # Given the previous lower sign, sum any number of rejections before a match.
    p, q = Q(63, 256), Q(67, 256)
    t = ((1-p, p), (1-q, q))
    h = (Q(1, 4), Q(3, 4))
    u = ((Q(64, 127), Q(63, 127)), (Q(63, 127), Q(64, 127)))
    for i in range(2):
        assert 1-sum(t[i][j]*h[j] for j in range(2)) >= Q(317, 512)
        assert sum(t[i][j]*h[j] for j in range(2)) >= Q(191, 512)
        for j in range(2):
            assert u[i][j] == t[i][j]*h[j] + sum(t[i][v]*(1-h[v])*u[v][j]
                                                   for v in range(2))
    assert Q(67, 63)**4 < Q(13, 10)


def short_weight():
    # Exact upper rounding of the PR 64 accepted-chain recurrence.
    # By complement symmetry the two-sided event can start with a fair sign.
    scale = 1 << 224
    a, b = [scale//2, 0], [0, scale//2]
    for _ in range(1, SHORT.n):
        na = [(64*x+63*y+126)//127 for x, y in zip(a, b)]
        nb = [0]+[(63*x+64*y+126)//127 for x, y in zip(a, b)]
        if len(na) < SHORT.low:
            na.append(0)
        a, b = na, nb[:SHORT.low]
    assert 30*(sum(a)+sum(b))*5 * 2**141 < 4*scale


def availability(c):
    count_tail(c)
    type_tail(c)
    print(f"  Six-link capacity < {c.k+160} bits has probability < 2^-{c.shortage-1}")
    lower(c.blocks, Q(191, 512), c.n, 237)
    assert (15 * 64**(c.n-1)) << (65+200) < 127**(c.n-1)
    if c == SHORT:
        short_weight()
        weights, goal = Q(4, 5*2**141), 141
    else:
        # Even for a fixed first bit, the next n-1 transitions suffice.
        lower(c.n-1, Q(63, 127), c.low-1, 157)
        weights, goal = Q(30, 2**157), 152
    failures = (weights + Q(15, 2**237) + Q(1, 2**200) + Q(30, 2**c.shortage)
                + Q(15, 2**160) + Q(15, 2**(c.k-65)))
    assert failures < Q(1, 2**goal)
    print(f"  Asymmetric source alone, all 15 links, abort < 2^-{goal}")


def main():
    accepted_chain()
    for c in (SHORT, LONG):
        print(f"{c.blocks} blocks, {c.n} retained bits")
        privacy(c)
        availability(c)
    for a, b, ell in ((8, 5, 330), (13, 7, 494)):
        size = comb(10**8+a, a)*comb(2*10**8+b, b)
        print(f"Monotone record, {a}+{b} changes, ceiling {((size-1).bit_length())} bits")
        assert size < 2**ell
    assert (10**8+1)**13 * (2*10**8+1)**7 < 2**539


if __name__ == "__main__":
    main()
