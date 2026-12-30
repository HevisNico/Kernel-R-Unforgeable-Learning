"""Rational bounds for the two-pulse race and its later reference.

Python 3.10+, standard library. All inequalities are on fractions. Decimal
upper bounds in the output are rounded upwards. The calculation assumes
the cell equations and independent uniform initial deficits on [0,50].
"""
from fractions import Fraction as Q


def exp_bounds(x):
    """Sum through degree 127 and bound the positive tail geometrically."""
    x = Q(x)
    assert 0 <= x <= 30
    term, total = Q(1), Q(0)
    for n in range(1, 129):
        total += term
        term *= x/n
    return total, total + term/(1-x/129)


def upper(x):
    return exp_bounds(x)[1]


def lower(x):
    return exp_bounds(x)[0]


def log_bounds(x):
    """log(x) = 2 atanh(z), with z between zero and one third."""
    z = (Q(x)-1)/(Q(x)+1)
    assert 0 <= z <= Q(1, 3)
    partial = 2*sum(z**n/n for n in range(1, 64, 2))
    return partial, partial + 2*z**65/(65*(1-z*z))


def ceiling(x):
    n = -((-x*10**6)//1)
    return f"{n//10**6}.{n%10**6:06d}"


def drain():
    """Integrate each nominal drain over its actual charge drop.

    For m' = -L m, the weighted cost is L/(10-L) times the
    endpoint difference of exp(10t)m. MARK has L > 10.
    """
    lo = hi = 0
    for start, end, m, n, copies in (
        (".02", ".04", "1", ".8", 1),
        (".04", "1.10", ".8", ".1", 1),
        ("1.10", "1.25", ".1", ".025", 9),
    ):
        t, u, m, n = map(Q, (start, end, m, n))
        # log(8) and log(4) reduce to multiples of log(2).
        factor = {Q("1.25"): 1, Q(8): 3, Q(4): 2}[m/n]
        rates = [factor*l/(u-t) for l in log_bounds(min(m/n, 2))]
        assert (rates[0]-10)*(rates[1]-10) > 0
        delta = n*lower(10*u)-m*upper(10*t), n*upper(10*u)-m*lower(10*t)
        costs = [copies*r*d/(10-r) for r in rates for d in delta]
        lo += min(costs)
        hi += max(costs)
    assert 80576 < lo <= hi < 80577


def pulse():
    # a t exp(-a t) <= h(t) <= a t by convolution. M h(.02) = .975.
    amax = 2*log_bounds(2)[1]
    ma_lo = Q(".997")*Q(".975")/Q(".02")
    ma_hi = Q("1.003")*Q(".975")*upper(Q(".02")*amax)/Q(".02")
    assert ma_hi*Q(".019") < Q(".975")
    assert ma_lo*Q(".021")/upper(amax*Q(".021")) > Q(".975")
    rise = ma_lo*Q(".000004")/upper(amax*Q(".000006"))
    assert rise > Q(".00019")
    error = Q(".00008")
    assert error < Q(".0001") < rise-error  # threshold .0251

    # Nominal and perturbed drains traverse the same charge levels.
    shift = Q(".001")+Q("1.23")*Q(".003")/Q(".997")
    assert shift < Q(".005")
    assert Q(".019")+Q("1.08")/Q("1.003") > 1
    assert Q(".021")+Q("1.23")/Q(".997")+Q(".000011") < Q("1.2999999")
    drain()
    # a I(10-a,1) = a (exp(10)/4 - 1)/(10-a)
    mass = amax*(upper(10)/4-1)/(10-amax)
    assert Q("1.2")*mass + ma_hi*Q(".021")*upper(".21") < 1100
    assert 75000 < 80576/upper(".05") and 80577*upper(".05")+1100 < 87000
    k = Q(".3")*(upper(".6")-1)*mass
    assert k < 220
    return k


def response(t):
    """Enclose h(t) with rational arguments, using 1.38629 < ln(4) < 1.38630."""
    a, b = Q("1.38629"), Q("1.38630")
    t = Q(t)
    lo = b/(b-Q(".5"))*(1/upper(t/2)-1/lower(a*t))
    hi = a/(a-Q(".5"))*(1/lower(t/2)-1/upper(b*t))
    return lo, hi


def readout():
    a, b = 2*log_bounds(2)[0], 2*log_bounds(2)[1]
    assert Q("1.38629") < a < b < Q("1.38630")
    peak = response(1)[1]
    assert peak < Q(".558") and 2*a > upper(".88630")
    low = (Q(".3")*lower("1.2"), Q(".3")*upper("1.2"))
    high = (Q(".3")*lower("1.8"), Q(".3")*upper("1.8"))
    assert low[0]*(a/4-peak/2) > Q(".005")/2
    assert high[1] < 4*Q(".997")
    # Use the entire .005 residual for upper bounds and zero for lower bounds.
    def q(t, gap, first, second, end):
        return (Q(".1")+end*Q(".005")+first[end]*response(t)[end]
                +second[end]*response(Q(t)-Q(gap))[end])

    assert q(".447", ".395", high, high, 1) < Q(".974")
    assert q(".510", ".405", high, low, 0) > Q("1.03")
    assert q(".580", ".395", low, high, 1) < Q(".966")
    assert q(".810", ".405", low, low, 0) > Q("1.015")
    assert Q(".510") + Q(".02") < Q(".545") < Q(".580") - Q(".02")
    assert Q(".405") + Q(".021") + Q(".02")/Q(".997") < Q(".447")
    assert Q(".019")+Q("1.08")/Q("1.003") > Q("1.095")
    assert Q(".405")+Q(".021")+Q("1.23")/Q(".997") < Q("1.660")
    log_lo, log_hi = (x+y for x, y in zip(log_bounds(2), log_bounds("1.25")))
    assert 1+log_lo/Q("1.1") > Q("1.660")
    assert Q(".81")+1+log_hi/Q(".08") < 14
    # Residuals from the previous pulse at reference, write and invalidation.
    assert Q(".1")+Q(".6")*peak*(1/lower(".999")+upper(".6")) < 1
    assert Q(".1")+Q(".9")/lower("1.5")+low[1]*peak < 1
    assert Q(".9")/lower("6.5") < Q(".005")
    # Optional independent smooth reserve densities, 32 cells per edge.
    shift = 12000*(upper(".00011")-1)
    assert shift < Q("1.321") and Q(".05")*shift/2 < Q(".034")
    eps = Q(".034")**32
    # (1+eps)/(1-eps) <= 1+3 eps. Bound its power by a geometric series.
    assert 1/(1-3*2560*eps) < 1+Q(1, 2**142)
    print("Grouped smooth-density variant: relative pointwise excess below 2^-142.")
    print("Probe thresholds, protected ERROR intervals and writer margins verified.")


def check():
    readout()
    k = pulse()
    # Each race costs B_A+B_B plus a surcharge (exp(10d)-1) B_later.
    low, high = lower(".00009"), upper(".00011")
    mismatch = (high-1)*87000 - (low-1)*75000
    correction = (high-low)*k
    f = 50+(1+high)*87000
    carry = f/lower("29.999999")
    h = (1+high)*(87000+k)+carry
    # The two reads may be shifted independently by up to 10^-7.
    clock = (f+h)*(upper(".000001")-1)
    sensor = 2*upper(13)*Q(".000001")
    total = mismatch + correction + carry + clock + sensor + Q(".01")
    assert total < Q("4.5")
    print("Rise > 0.00019. Nominal drain in (80576, 80577). B in (75000, 87000).")
    print("Upper bounds on gap, correction, carry, clock and read errors:",
          *(ceiling(x) for x in (mismatch, correction, carry, clock, sensor)))
    print("Total including 0.01 arithmetic allowance <=", ceiling(total))

    # Keeping estimates in [5,45] retains all U in [9.5,40.5].
    p = (45-5-2*Q("4.5"))/50
    assert p == Q(".62")
    # Apply Markov to ((1-p)/p)^X for X ~ Binomial(5120,p).
    assert (4*p*(1-p))**2560 < Q(1, 2**215)
    print("Retention >= 0.62. Probability of fewer than 2560 of 5120 < 2^-215.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
