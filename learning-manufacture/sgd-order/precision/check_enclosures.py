"""Exhaustive forward enclosures using only integers, no transcendental library.

At each tested n we include the entire initialization interval [-1,1]
and the full allowed additive error interval after each training step.
The proof for arbitrary n is independent of this finite verification.
"""

from fractions import Fraction as Q
from math import factorial

from fixture import catalogue

S = 2**128
M = 64


def ceil_ratio(x, y):
    return -((-x)//y)


def fixed(q):
    z = q*S
    assert z.denominator == 1
    return z.numerator


def exp_bound(x):
    """Enclose S*exp(x/S) for 0 <= x/S <= 3.

    Each truncated Horner step loses <1 unit. Their propagated sum is
    <exp(3)<27 units. The omitted Taylor tail costs <1 further unit.
    """
    assert 0 <= x <= 3*S
    h = S
    for j in range(M, 0, -1):
        h = S + (x*h)//(j*S)
    return h, h+28


def residual(u, w):
    """Enclose S*u_real/(1+exp(u_real*w_real)), signed and directed."""
    z = abs(u*w)
    low = exp_bound(z//S)[0]
    high = exp_bound(ceil_ratio(z, S))[1]
    lo = (S*S)//(S+high)
    hi = ceil_ratio(S*S, S+low)
    if u*w < 0:
        lo, hi = S-hi, S-lo
    return min(u*lo, u*hi)//S, ceil_ratio(max(u*lo, u*hi), S)


def step_at(u, v, w):
    a, b = residual(u, w)
    c, d = residual(v, w)
    return w+a+c, w+b+d


def step(span, u, v, noise):
    lo, hi = span
    assert lo <= hi
    if u*u+v*v < 4*S*S:
        # Positive derivative everywhere.
        return step_at(u, v, lo)[0]-noise, step_at(u, v, hi)[1]+noise
    # The gain step has negative derivative throughout this enclosure.
    # sech^2(x) >= 1-x^2 gives an exact test without evaluating cosh.
    w = max(abs(lo), abs(hi))
    assert (u*u+v*v-4*S*S)*4*S**4 > (u**4+v**4)*w*w
    return step_at(u, v, hi)[0]-noise, step_at(u, v, lo)[1]+noise


def score(span):
    # sigma(5w) = 1/(1+exp(-5w)).
    return residual(S, -5*span[0])[0], residual(S, -5*span[1])[1]


def exhaustive(n):
    data = catalogue(n)
    scale = 1 << data.k
    size = 1 << n
    noise = fixed(Q(1, 1024*scale*size))
    start = (-S, S)
    for u, v in data.warm:
        start = step(start, fixed(u), fixed(v), noise)
    assert max(map(abs, start)) <= 3*S//scale**4 + 3*noise
    states = [(start, fixed(data.anchor[1]))]
    for pair in data.pairs:
        u, v = map(fixed, pair)
        states = ([(step(span, carry, u, noise), v) for span, carry in states]
                  + [(step(span, carry, v, noise), u) for span, carry in states])
    last = fixed(data.last)
    spans = [step(span, carry, last, noise) for span, carry in states]
    cut = sorted(spans)
    gap = min(y[0]-x[1] for x, y in zip(cut, cut[1:]))
    assert 10*gap*size*scale > 9*S
    results = [check_scores(spans, n, data.k, 0)]
    for m, (u, v) in enumerate(data.gain, 1):
        a, b = fixed(u), fixed(v)
        spans = [step(span, a, b, noise) for span in spans]
        results.append(check_scores(spans, n, data.k, m))
    print(n, size, len(results), min(x[0] for x in results), *results[-1])


def check_scores(spans, n, k, m):
    size = 1 << n
    b = n+k-m
    factor = 1 << (b-2)
    ordered = list(map(score, spans))
    # Fix all signs except the first three. Check every group of eight.
    for i in range(0, size, 8):
        block = sorted(ordered[i:i+8])
        assert all((y[1]-x[0])*factor < S for x, y in zip(block, block[3:]))
        assert (block[-1][1]-block[0][0])*factor < 3*S
    out = sorted(ordered)
    gap = min(y[0]-x[1] for x, y in zip(out, out[1:]))
    assert 4*gap*factor > S
    assert 4*out[0][0] > S and 4*out[-1][1] < 3*S
    assert 3*(out[-1][1]-out[0][0])*factor < S*size

    # Bins of floor(2^b p), including every point of each enclosure.
    def indices(span, b):
        return tuple(x*(1 << b)//S for x in span)

    fine = [indices(z, b) for z in out]
    assert all(x[1] < y[0] for x, y in zip(fine, fine[1:]))
    coarse = [indices(z, b-1) for z in out]
    moving = sum(x != y for x, y in coarse)
    fixed_bins = len({x for x, y in coarse if x == y})
    assert 8*(moving+fixed_bins) <= 7*size
    return gap*factor*1000000//S, moving, fixed_bins+moving


def check_constants():
    """Rational checks on the slack in the estimates uniform over n >= 4."""
    e = Q(1, 1024)  # upper bound on epsilon
    u = 1+4*e
    assert (Q(2, 3))**8 < Q(1, 16)
    assert 1-(1-u**2/4)/2 < Q(2, 3)
    assert 4+8*e < 5
    assert u**4*e < 1  # (1+epsilon)^2 * sech^2 >= 1+2*epsilon-u^4*epsilon^2
    assert 1-10*Q(1, 256) > Q(".95")
    assert Q(5, 2)**4/8 < 5
    assert 1/(1-e/2) < Q("1.002")
    assert (Q(".501")+e**3)*Q("1.002") < Q(".51")
    assert 1-5*Q(".51")**2/96-e/2 > Q(".985")
    slope = Q(5, 4)*(1-(5*Q(".51")/8)**2)
    assert Q(".95")*Q(".985")*slope/4 > Q(".26")
    assert Q(20, 4096) < Q(".005")
    for distance, bound in ((3, 1), (7, 3)):
        assert Q(5, 16)*Q("1.002")*(distance+144*e)+Q(".005") < bound
    assert Q(2, 16)+Q(5, 8)*Q("1.002")**2 < 1
    assert Q(4, 16)+Q("1.002")/2 < 1


def main():
    check_constants()
    assert 2*S*3**(M+1) < factorial(M+1) and M+2 >= 6
    assert fixed(Q(1, 2)) == S//2
    print("n profiles suffix_lengths min_scaled_gap final_scaled_gap "
          "final_crossing_hulls final_transcript_upper_at_n+1")
    for n in range(4, 13):
        exhaustive(n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
