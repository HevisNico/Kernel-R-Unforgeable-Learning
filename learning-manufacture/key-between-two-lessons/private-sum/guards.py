"""Rational bounds for the guard inequalities in the accompanying proof.

Uses the Python standard library. All decisions use integers or fractions.
The finite checks certify constants. The trajectory arguments are in README.md.
"""
from fractions import Fraction as Q
from functools import lru_cache


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


@lru_cache(maxsize=None)
def ex(x):
    """Enclose exp(x) using positive terms through degree 120 and a tail bound."""
    x = Q(x)
    if x < 0:
        lo, hi = ex(-x)
        return 1 / hi, 1 / lo
    require(0 <= x < 122, "Taylor range")
    term = total = Q(1)
    for k in range(1, 121):
        term *= x / k
        total += term
    tail = (term * x / 121) / (1 - x / 122)
    return total, total + tail


def lo(x):
    return ex(Q(x))[0]


def hi(x):
    return ex(Q(x))[1]


def log_box(value, lower, upper):
    require(hi(lower) < value < lo(upper), "log bracket")
    return Q(lower), Q(upper)


a0, a1 = log_box(4, "1.38629", "1.38630")
half = Q(1, 2)


def h(t):
    """Independent enclosures for the two factors, for positive t <= 1."""
    t = Q(t)
    require(0 < t <= 1, "h domain")
    x = lo(-half * t) - hi(-a0 * t)
    y = hi(-half * t) - lo(-a1 * t)
    require(x > 0, "positive difference here")
    return a1 * x / (a1 - half), a0 * y / (a0 - half)


def check():
    # A pulse, including the READY band of the auxiliary at the first contact.
    eps = Q(".00001")
    k0, k1 = Q(".997"), Q("1.003")
    rm, span = Q(".025"), Q(".975")
    require(a0 / 4 > half * hi(-half), "positive derivative of h at one")
    h1 = h(1)[1]
    require(h1 < Q(".558"), "response upper bound")
    m0 = k0 * span / h(".02")[1]
    m1 = k1 * span / h(".02")[0]
    require(35 < m0 < m1 < 37, "sensor gain")
    require(rm + eps + m1 * h(".019")[1] < 1, "no earlier mark")
    require(rm - eps + m0 * h(".021")[0] > 1, "mark reached")
    require(m0 * a0 / 4 > half * span, "strict crossing")
    t_s_max = Q(".021") + Q(".02") / k0
    t_e_min = Q(".019") + Q("1.08") / k1
    t_r_max = Q(".021") + Q("1.23") / k0
    require(t_s_max < Q(".042"), "MARK end")
    require(t_e_min > Q("1.095") and t_r_max < Q("1.26"), "cycle")
    lm = log_box(Q("1.25"), ".223", ".224")[1] * k1 / Q(".02")
    ls = 3 * a1 / 2 * k1 / Q("1.06")
    le = a1 * k1 / Q(".15")
    # Per-sensor work includes any allowed action. The looser count also
    # covers three ERROR sensors during the initial idle interval.
    require(max(m1 * a1, Q("1.5") * lm, Q(".8") * ls,
                Q(".9") * le) < 52, "per-sensor work")
    require(3 * 52 + 3 * 4 * k1 * a1 < 174 < 500, "work before first exit")
    print("PASS  Sensor, work and power bounds over the independent 0.3% box")

    cap = 4*k0
    # A trained central port from any allowed initial sensor state.
    require(lo(a0 * k0 / Q(".15") * Q(".001")) * rm > rm + eps,
            "initial ERROR exits by .001")
    b0, b1 = Q(".08") - eps, Q(".08") + eps
    g_lo = Q("1.2") * lo(-eps)
    g_hi = Q("1.2") * hi(eps * 9)
    require(Q(".1") + eps + g_hi * h1 < 1, "silent training")
    require((eps + g_hi*h1) * hi("-11.5") < eps, "initial pilot residual")
    G0, G1 = g_lo * lo(".6"), g_hi * hi(".6")
    require(2 < G0 < G1 < 3 < cap, "post-training")
    require(Q(".1") + eps + G1 * h(".451")[1] < 1, "no early FIRE")
    require(Q(".1") - eps + G0 * h(".452")[0] > 1, "FIRE upper date")
    require(G0 * a0 / 4 > Q(".45"), "strict FIRE crossing")
    log0, log1 = log_box(Q("2.5"), ".9162", ".9164")
    require(Q(".832") < log0 / Q("1.1") < log1 / Q("1.1") < Q(".834"),
            "SLOW at cap")
    require(Q(".452") + 1 + log1 / b0 < 13 < 24, "pilot recovery")
    require(Q(".452") < Q(".65") < Q(".65") + t_s_max < Q("1.451"),
            "side MARK during FAST")
    require(Q(".65") + t_r_max < Q(".451") + 1 + Q(".832"), "side protected")
    require(b1 + 10 * Q(".1") < Q("1.1") < b0 + 11 * Q(".1"), "projection")
    require(Q(".452") + 1 + Q(".834") < Q("2.29"), "trained episode")
    # Two silent pulses per outer port, five if the gate is being prepared.
    require((eps+g_hi*h1)*hi("-11.5") < eps, "24-unit gap")
    g0, g1 = Q(".3")*lo(Q("1.2")-eps), Q(".3")*hi(Q("1.2")+9*eps)
    c0, c1 = 4*k0, 4*k1
    require(Q(".995") < g0 < g1 < Q(".997") < g_hi, "outer gain")
    require(Q(".3")*lo(3-eps) > c1, "saturated side gain")
    require(Q("2.24") < Q(".451")+Q("1.832") and
            Q("1.24")+t_e_min > Q(".452")+Q("1.834"), "side training window")
    print("PASS  Preparation over full birth bands, two receiver gains and two capped gate gains")

    def below(t, u):
        return g1*(h(t)[1]+h(u)[1]) < Q(".9")

    def above(t, u):
        return g0*(h(t)[0]+h(u)[0]) > Q(".9")

    # All receiver pulses stay on the rising part until the first crossing.
    require(below(".53",".53") and above(".54",".54"), "tie latency bounds")
    require(below(".800",".370") and above(".745",".405"), "mixed latency bounds")
    cases = ((".14", ".30", ".67", ".84"), (".14", ".64", ".94", "1.045"),
             (".57", ".64", "1.10", "1.18"))
    for low, high, left, right in cases:
        require(t_s_max < Q(left)-Q(high) < Q(right)-Q(low) < 1, "receiver MARK before FIRE")
        require(1 < t_e_min and t_r_max < Q("1.832"), "receiver ERROR covered")
    print("PASS  Receiver FIRE in (0.67,0.84), (0.94,1.045) or (1.10,1.18)")

    # Two copies, two pilot inputs, no decision on the internal edge.
    require(Q(".84")+Q(".015") == Q(".855"), "latest early on first wire")
    require(Q(".445")+Q(".451") == Q(".896") and
            Q(".455")+Q(".452") == Q(".907"), "first pilot")
    require(Q(".94")+Q(".005") > Q(".907"), "first copy after pilot in other cases")
    require(Q(".455")+t_s_max < Q(".67")+Q(".005"), "first pilot MARK")
    require(G0*h(".425")[0]+c0*h(".025")[0] > Q(".9"), "early pilot by .880")
    require(Q("1.672") < Q(".005")+Q("1.832"), "early, both copies expire")
    r0, r1 = Q("2.728"), Q("2.741")
    require(Q(".896")+Q("1.832") == r0 and Q(".907")+Q("1.834") == r1, "reopen")
    require(Q("1.18")+Q("1.015") < r0, "direct input expired")
    require(Q("1.045")+Q("1.672") < r0, "split delay expired")
    require(Q("1.10")+Q("1.666")-r1 == Q(".025"), "late lower tail")
    require(Q("1.18")+Q("1.672")-r0 == Q(".124"), "late upper tail")
    require(Q("2.852") < Q("2.895"), "delayed pulse expires before second pilot")
    residual = c1*(hi(a1*Q(".124"))-1)/4
    require(residual < Q(".19"), "late residual bound")
    require(residual + G1*h(".2")[1] < Q(".9"), "second FIRE after .2")
    require(G0*a0/4 > Q(".45"), "second pilot monotone until FIRE")
    tail = c0 * a0/4 * Q(".025") * lo(-(Q("3.34")-r0)/2)
    require(G0*h(".435")[0] + tail > Q(".9"), "second FIRE early on late rejection")
    require(Q("2.905")+Q(".435") == Q("3.34") < Q("3.343")
            < Q("2.895")+Q(".451") == Q("3.346"), "public separation")
    require(Q("2.905")+Q(".452")+Q("1.834") < Q("5.2"), "last reopening")
    require(Q(".455")+t_r_max < Q("2.895"), "separate central sensor cycles")
    require(Q("1.18")+Q(".672")+t_r_max < Q("5.2"), "side sensors reset")
    require(50*hi(-68) < Q(1, 2**92), "quantized release")
    print("PASS  Two-copy gate, strict public cutoffs 0.88 and 3.343, release deficit < 2^-92")

    # Compare moments of any two protected sensors with no movement.
    require(Q(".075")/k1 > Q(".074"), "ERROR half time")
    U = lo("10.95")*(Q(".05")+Q(".025")*lo(".74"))
    require(U > 5800, "moment minimum")
    raw = m1*a1*Q(".021")*hi(".21")
    dt = Q(".002")+Q("1.23")*(1/k0-1/k1)
    ratio = Q("1.10")
    require(raw < Q("1.4") and dt < Q(".0094") and hi(10*dt)+raw/U < ratio,
            "ratio for every pair of sensors")
    main = Q(".17")
    require(g1*a1/(10-a1) < main, "weighted main contribution")
    # beta solves the first split. gamma(u) solves the second split.
    require(below(".78",".387") and above(".78",".390"), "beta")
    require(below(".70",".418") and above(".70",".422"), "gamma left")
    require(below(".86",".365") and above(".86",".368"), "gamma right")
    left = lo("-3.90") - ratio*(hi("-4.18")+hi("-7")) - 2*main/U
    right = ratio*(hi("-7.8")+hi("-3.87")) + 2*main/U - lo("-3.68")
    require(left > Q(".002") and right < -Q(".001"), "intermediate value signs")
    print("PASS  Protected moment ratio < 1.10, opposite calibration signs on [0.70,0.86]")
    print("PASS  Exact-state solution exists for every device in the 0.3% box")


if __name__ == "__main__":
    check()
