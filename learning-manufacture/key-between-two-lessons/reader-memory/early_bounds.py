"""Integer certificates for splitting the public ranks. No simulation estimates."""
from fractions import Fraction as Q
from math import comb

from early import EARLY_BITS, LOSS, PREFIX
from pinned import bounds


def root_up(x, r):
    scale = 1 << 48
    lo, hi = 0, scale
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**r * x.denominator >= x.numerator * scale**r:
            hi = mid
        else:
            lo = mid
    assert (hi-1)**r*x.denominator < x.numerator*scale**r <= hi**r*x.denominator
    return Q(hi, scale)


def pgf(t):
    # Rejection submask with p = 317/512. Count movable sites in 512 blocks.
    a, b, c, d = 1, 0, 0, 0
    x, y = t.numerator, t.denominator
    for _ in range(512):
        a, b, c, d = (195*y*(a+b+c+d), 317*(y*a+x*d), 317*y*b, 317*x*c)
    den = (512*y)**512
    return Q((((a+b+c+d) << 256)+den-1)//den, 1 << 256)


def capacity(length, parts, cutoff, r, ten_thousandths, exponent, goal):
    # Bound H(M) (z^r / t^(r+1))^M for every possible M by its largest term.
    assert length % 512 == 0
    t = Q(ten_thousandths, 10000)
    q = Q(12, 125)
    z = q*root_up(q, r)+(1-q)*root_up(1-q, r)
    ratio = z**r / t**(r+1)
    scale = 1 << 40
    scaled = ratio*scale
    u = -(-scaled.numerator // scaled.denominator)
    assert 0 < ratio <= Q(u, scale) < 1 and 0 < t < 1
    k, offset = 96*parts, 112*parts

    def rising(m):
        return u*(m+offset+1)**k > scale*(m+offset)**k

    lo, hi = 0, 6*length
    while lo < hi:
        m = (lo+hi)//2
        if rising(m):
            lo = m+1
        else:
            hi = m
    m = lo
    assert 0 < m < 6*length and rising(m-1) and not rising(m)
    assert ((m+offset)**k * u**m <
            ((64*parts)**k * 6**(24*parts)) << (40*m+exponent))

    f = pgf(t)
    count = (6*length//512)*(r+1)
    assert f.numerator**count << (cutoff+exponent+goal*(r+1)) < f.denominator**count
    print(f"PASS  {length:5} blocks, {parts} partition(s), peak {m}, "
          f"capacity below {cutoff} bits has probability < 2^-{goal}")


def bin_tail():
    d = LOSS+1
    # Ratio of successive terms is (j+6)/(2j+2), decreasing in j.
    tail = Q(comb(d+5, 5), 1 << d) / (1-Q(d+6, 2*d+2))
    assert tail < Q(1, 1 << 160)
    assert EARLY_BITS-5-LOSS > 17*8+6*7
    assert 6+LOSS == 198
    print(f"PASS  Dyadic loss above {LOSS} bits in six independent ranks < 2^-160")


def conditional(case):
    # At fixed admissible frame, before binning. Charge the six donor ranks.
    p = 1-Q(1, 1 << 70)
    bad = Q(2, 1 << 160) + Q(1, 1 << (case.k-65))
    assert 15**2 * 2**case.b * bad < (1-p)**2
    degree = (case.n-1)//144
    for bits, general, uniform in ((0, 59, 134), (1, 59, 133), (8, 55, 126), (16, 51, 118)):
        menu = 1 << bits
        assert 15**2 * menu * degree * 2**case.b * 2**(2*general) < (1 << 144)*p**2
        assert 15*menu*degree*2**uniform < (1 << 144)*p
    print(f"PASS  n={case.n} public pass > 1-2^-70, all four feedback budgets")


def source():
    # The same asymmetric tape law as reader-meters. All cuts align to segments.
    bounds.accepted_chain()
    f = ((Q(193, 192), Q(63, 64)), (Q(63, 64), Q(67, 64)))
    for i in range(2):
        for j in range(2):
            odds = f[i][1]*f[1][j]/(9*f[i][0]*f[0][j])
            assert Q(12, 125) <= odds/(1+odds) <= Q(113, 125)
    assert PREFIX[bounds.SHORT] == 3584 and PREFIX[bounds.LONG] == 4096
    assert EARLY_BITS == 376
    capacity(3584, 1, EARLY_BITS, 2, 9324, 372, 149)
    capacity(4096, 1, EARLY_BITS, 2, 9315, 389, 206)
    capacity(20480, 2, bounds.SHORT.k+160+198, 6, 9615, 1036, 167)
    capacity(22528, 2, bounds.LONG.k+160+198, 6, 9614, 1061, 224)
    bin_tail()
    for c, early, joint, goal in ((bounds.SHORT, 149, 167, 141),
                                  (bounds.LONG, 206, 224, 152)):
        bounds.privacy(c)
        conditional(c)
        assert c.blocks % 512 == PREFIX[c] % 512 == 0
        bounds.lower(c.blocks, Q(191, 512), c.n, 237)
        assert (15*64**(c.n-1)) << (65+200) < 127**(c.n-1)
        if c == bounds.SHORT:
            bounds.short_weight()
            weight = Q(4, 5 << 141)
        else:
            bounds.lower(c.n-1, Q(63, 127), c.low-1, 158)
            weight = Q(30, 1 << 158)
        per_pool = (Q(1, 1 << early)+Q(1, 1 << joint)+Q(2, 1 << 160)
                    + Q(1, 1 << (c.k-65)))
        assert (weight+Q(15, 1 << 237)+Q(1, 1 << 200)+15*per_pool) < Q(1, 1 << goal)
        print(f"PASS  n={c.n} all source aborts on 15 links < 2^-{goal}")


if __name__ == "__main__":
    source()
