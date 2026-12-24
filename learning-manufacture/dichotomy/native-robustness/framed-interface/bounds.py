"""Rational endpoint checks for the framed front end. Python 3.10+, standard library."""
from fractions import Fraction as Q
from functools import lru_cache


@lru_cache(None)
def exp_bounds(x):
    """Enclose exp(x) for rational |x| <= 12, by Taylor and a geometric tail."""
    x = Q(x)
    assert abs(x) <= 12
    if x < 0:
        lo, hi = exp_bounds(-x)
        return 1 / hi, 1 / lo
    term = total = Q(1)
    for k in range(1, 41):
        term *= x / k
        total += term
    # From term 41 on, consecutive ratios are <= x/42.
    return total, total + term * x / 41 / (1 - x / 42)


def elo(x):
    return exp_bounds(Q(x))[0]


def ehi(x):
    return exp_bounds(Q(x))[1]


def log_check(lo, ratio, hi):
    assert ehi(lo) < Q(ratio) < elo(hi)
    return Q(lo), Q(hi)


A, B = log_check("1.38629436", 4, "1.38629437")
K = Q(1, 2)
T = Q(".9")
RES = Q(".0001")
LOW, HIGH = Q(".997"), Q("1.003")


@lru_cache(None)
def h(u):
    """Enclose H(u), including the post-pulse tail, at a nonnegative rational u."""
    u = Q(u)
    assert u >= 0
    if u > 1:
        lo, hi = h(1)
        return lo * elo(-K * (u - 1)), hi * ehi(-K * (u - 1))
    # a/(a-k) decreases in a, and the difference increases.
    return (B / (B - K) * (elo(-K * u) - ehi(-A * u)),
            A / (A - K) * (ehi(-K * u) - elo(-B * u)))


def hl(u):
    return h(Q(u))[0]


def hu(u):
    return h(Q(u))[1]


def gain(fraction):
    return LOW * Q(fraction) * T / hu(1), HIGH * Q(fraction) * T / hl(1)


def separated_upper(gain_hi, gap):
    """Cover 0 <= age of later pulse <= 1 by 40 closed bins, all gaps >= gap."""
    return max(gain_hi * (hu(Q(i+1, 40)) + hu(max(Q(1), gap + Q(i, 40))))
               + RES for i in range(40))


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert A * elo(-B) > K * ehi(-K)  # H increasing through the pulse
    assert Q(".55766") < hl(1) <= hu(1) < Q(".55767")

    # Auxiliary READY, MARK, SILENT and ERROR, with the nominal thresholds.
    m0_lo, m0_hi = Q(".975") / hu(".02"), Q(".975") / hl(".02")
    assert HIGH * m0_hi < 37
    assert HIGH * m0_hi * hu(".018") < Q(".975")
    assert LOW * m0_lo * hl(".022") > Q(".975")
    for start, duration, left, right in [
            (".022", ".02", "0", ".05"),
            (".018", "1.08", "1.09", "1.11"),
            (".022", "1.08", "1.09", "1.11"),
            (".022", "1.23", "1.24", "1.27")]:
        assert Q(left) < Q(start) + Q(duration) / HIGH
        assert Q(start) + Q(duration) / LOW < Q(right)
    # lm < 12, ls < 2, le < 10. Conservative upper bound on work.
    assert elo(Q(".24") / HIGH) > Q(5, 4)
    assert elo(Q("2.12") / HIGH) > 8
    assert elo(Q("1.5") / HIGH) > 4
    assert B < Q("1.4") and 4 * HIGH < 5
    assert (3 * 5 + 1) * Q("1.4") + Q("1.1") + 3 * (37 * Q("1.4") + 12 + 6 + 8) < 500
    ln_lo, ln_hi = log_check(".916", "2.5", ".917")
    assert 1 + ln_lo / Q("1.1") > Q("1.83")
    assert 1 + ln_hi / Q(".08") < 13
    assert T * ehi(-K * 20) < RES
    print("PASS  auxiliary, energy and re-entry bounds")

    a_lo, a_hi = gain(".8")
    b_lo, b_hi = gain(".57")
    assert b_hi < a_hi < 4 * HIGH
    assert a_hi * hu(1) + RES < T
    assert a_hi * (hu(1) + hu(".10")) + RES < T
    assert 2 * a_lo * min(hl(".36"), hl("1.81")) > T
    print("PASS  coincidence and retiming, skew through 1.45")
    assert a_lo * (hl(1) + hl("3.70")) > Q(".903")
    assert separated_upper(a_hi, Q(3)) < Q(".886")
    print("PASS  standalone T4, all skews through 2.70 fire, all skews from 3 stay silent")

    # Exact-rest nominal critical gap. Bracket the minimizer and then the minimum.
    left, right = Q(".9959158"), Q(".9959159")
    assert ehi(B * left) < Q(".8") * A / (K * hu(1))
    assert elo(A * right) > Q(".8") * B / (K * hl(1))
    lower = elo(K * left) * (Q("1.25") - hu(right) / hl(1))
    upper = ehi(K * right) * (Q("1.25") - hl(left) / hu(1))
    assert ehi(-K * Q("1.77265")) < lower <= upper < elo(-K * Q("1.77264"))
    print("PASS  isolated nominal T4, 2.77264 < critical skew < 2.77265")

    assert 4 * HIGH * hu(".19") + RES < T
    assert 4 * LOW * hl(".20") > T
    assert Q("1.2") * HIGH * hu(1) + RES < T
    assert Q("1.2") * HIGH * ehi(".6") < 4 * LOW
    assert Q("1.2") * LOW * elo(".6") * hl(".50") > T
    print("PASS  OR, register read, write and guard")

    # A probe alone, or in the first .20 after the later input, cannot fire.
    assert b_hi * (hu(1) + hu(".20")) + RES < T
    # Late data is within .46 before the probe.
    assert b_lo * (hl(1) + hl("1.46")) > T
    # With early data the gap is >= .79. Each closed bin is covered in full.
    assert separated_upper(b_hi, Q(".79")) < Q(".89")
    print("PASS  selector, 40 intervals cover the entire early-data case")

    assert Q(".30") + Q(".50") + Q(".01") < Q(".90")
    assert Q(".92") + Q(".36") + Q(".01") < Q("1.30")
    assert Q(".30") + Q("1.27") < Q("1.83")
    assert Q(".30") + Q(".20") < Q(".67")
    assert Q(".68") + Q(".30") + 1 < Q(".19") + Q("1.83")
    assert Q("1.30") - (Q(".30") + Q(".20") + Q(".01")) >= Q(".79")
    assert Q("1.32") - (Q(".67") + Q(".19")) <= Q(".46")
    assert Q(".68") + Q(".30") + Q(".20") + Q(".01") < Q("1.30")
    assert Q("1.32") + 1 + Q(".01") < Q("2.90")
    assert Q("2.92") - (Q("1.30") + Q(".20")) < Q("1.45")
    print("PASS  slot, veto and final output timing")


if __name__ == "__main__":
    check()
