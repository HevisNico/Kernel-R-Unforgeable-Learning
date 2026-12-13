"""Exact integer checks. No measurements and no floating-point proof steps."""
from fractions import Fraction as F
from math import comb, log2

if not __debug__:
    raise RuntimeError("Enable assertions")

N, K, W = 6400, 6543, 2638


def cost(r):
    return (r+1)**2 / (4*r)


def privacy(name, rx, rs, bits, confirmation):
    a, b = cost(rx), cost(rs)
    # The minimum of binom(n,r)/a^r over this interval is at an endpoint.
    for r in (W, N//2):
        numerator = comb(N, r) * a.denominator**r * b.denominator**K
        divisor = a.numerator**r * b.numerator**K
        assert numerator > divisor << bits
        print(f"{name}, r={r}. Effective bits before private period screen",
              f"{log2(numerator)-log2(divisor):.5f}")
    # Cauchy on the removed private words. Squared renormalisation costs < 2.
    assert bits >= 6192 and 65 - bits <= -6000 and F(16, 15)**2 < 2
    # Public period failure via the squared likelihood under the uniform seed.
    assert (b.numerator**K << (65+6460)) < (b.denominator**K << K)
    p = 1-F(1, 2**3230)
    # Square both sides. The final factor 15 includes the public marginal step.
    assert 15**2 * F(2**(4864+352+674+288), 2**(bits-1)) < p*p
    assert 660 * (rs/(1+rs))**144 * 2**confirmation < p
    print(f"PASS  {name}. Conditional TV < 2^-144, confirmation < 2^-{confirmation}")


def lower(n, p, k, bits):
    # Exponential moment bound at the optimal rational tilt for a lower tail.
    assert 0 < k < n*p
    a, b = p.numerator, p.denominator
    x = (n*a)**k * (n*(b-a))**(n-k)
    y = (b*k)**k * (b*(n-k))**(n-k)
    assert x << bits < y


def accepted_chain():
    # A has stationary mean 1/4 and copies its previous value with chance 1/64.
    # B is fresh with mean 3/4. Sum rejected steps before the next match.
    p, q = F(63, 256), F(67, 256)
    t = ((1-p, p), (1-q, q))
    h = (F(1, 4), F(3, 4))
    u = ((F(64, 127), F(63, 127)), (F(63, 127), F(64, 127)))
    for i in range(2):
        for j in range(2):
            assert u[i][j] == t[i][j]*h[j] + sum(t[i][v]*(1-h[v])*u[v][j]
                                                   for v in range(2))
    # For the two-sided event the first sign may be fair by symmetry.
    # Upper round at each addition. The high-weight side is its reflection.
    scale = 1 << 224
    a, b = [scale//2, 0], [0, scale//2]
    for _ in range(1, N):
        na = [(64*x+63*y+126)//127 for x, y in zip(a, b)]
        nb = [0]+[(63*x+64*y+126)//127 for x, y in zip(a, b)]
        if len(na) < W:
            na.append(0)
        a, b = na, nb[:W]
    bad = 30*(sum(a)+sum(b))
    assert bad * (1 << 141) * 5 < 4*scale
    print("PASS  Weight failure over 15 links < (4/5) 2^-141.",
          "Certified exponent", f"{224-log2(bad):.5f}")
    assert (15*64**(N-1)) << (65+200) < 127**(N-1)


def yield_bound():
    # Count matches on an edge, then count candidate centres on the two grids.
    lower(20480, F(191,512), N, 237)
    assert (20480//2-1)//2*15 == 76785
    lower(76785, (F(63,64)*F(5,8))**3, 16000, 190)
    # Exact conditional odds for a centre between two public rejections.
    f = ((F(193,192), F(63,64)), (F(63,64), F(67,64)))
    for u in range(2):
        for v in range(2):
            z, o = 9*f[u][0]*f[0][v], f[u][1]*f[1][v]
            assert F(3,32) <= o/(z+o) <= F(1,8)
    lower(32000, F(3,32), 2000, 290)
    # For at least 2,000 minority symbols, every complete word is this light.
    assert 10240 < 2**14
    assert 2**(K+160+60*14+200) * 29**32000 < 32**32000 * 7**2000
    accepted_chain()
    failures = (15*F(1,2**237) + 2*F(1,2**190) + F(1,2**290) + F(1,2**200)
                + F(4,5*2**141) + F(1,2**200) + F(1,2**160) + F(1,2**(K-65)))
    assert failures < F(1,2**141)
    print("PASS  Guarded asymmetric model. All source aborts together < 2^-141")


if __name__ == "__main__":
    privacy("Guarded", F(67,63)**4, F(1), 6192, 134)
    lam = F(131*385, 3*127**2)
    privacy("Original, matched", lam**4, lam**2, 6207, 126)
    yield_bound()
