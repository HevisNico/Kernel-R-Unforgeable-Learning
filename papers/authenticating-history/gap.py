"""Opposite arrival orders on a single, fixed Kernel R cell.

Run with Python 3.10+ and no packages. See model/CELL.md at
HevisNico/kernel-R commit 0872fded225d4495560c4e847ccb59c2fa7e1929.
From nominal READY rest and E=100, drive A then B (or B then A) at
0 and t, followed by A+C at 3 in BOTH orders. Observe the cell at 17.
Only the five fixed per-port parameters vary in their +/-0.3% box.

All work integrals use weight exp(10*time). A real-valued gap can
compensate a change in work. This numerical check neither requires nor
demonstrates the ability to set a physical clock that accurately.
"""
from dataclasses import dataclass
from decimal import Decimal as R, localcontext
from itertools import product


PRECISION = 160
LOW, HIGH = R(".997"), R("1.003")
LEFT, MID, RIGHT = R(".25"), R(".375"), R(".5")
EARLY, LATE = R(".53"), R(".56")


def I(k, u):
    """Integral of exp(k*s) from 0 to u."""
    return ((k*u).exp() - 1)/k if k else u


def h(u):
    return a/(a-R(".5")) * ((-u/2).exp() - (-a*u).exp())


with localcontext() as ctx:
    ctx.prec = PRECISION
    a = R(4).ln()
    LM, LS, LE = R("1.25").ln()/R(".02"), R(8).ln()/R("1.06"), a/R(".15")
    M = R(".975")/h(R(".02"))
    g = R(".3")
    learned = g*R(".6").exp()
    G = learned + R("1.2")
    c = g*h(R(1))*R(-1).exp()
    slow = R("2.5").ln()/R(".08")
    D = a*I(10-a, R(1)) + R("1.1")*R(10).exp()*I(R(10), slow)


def crossing(s, gain, level, lo, hi):
    """First age when READY excess reaches level, from initial excess s."""
    def excess(u):
        return s*(-u/2).exp() + gain*h(u)

    assert excess(lo) < level < excess(hi)
    # Positive slope whenever excess <= level throughout [0,hi].
    assert gain*a*(-a*hi).exp() > level/2
    u = (lo+hi)/2
    for _ in range(10):
        q = excess(u)
        if abs(q-level) < R("1e-150"):
            return u
        u -= (q-level)/(gain*a*(-a*u).exp() - q/2)
        assert lo < u < hi
    raise ArithmeticError("unresolved threshold")


@dataclass(frozen=True)
class Port:
    j: R      # J, including READY main and full gain actuation
    probe: R  # auxiliary cost only, without gain actuation


def port(m=1, mark=1, silent=1, error=1, cap=1):
    """One port with multiplicative fabrication factors."""
    assert all(LOW <= x <= HIGH for x in (m, mark, silent, error, cap))
    assert max(learned, R("1.2")) < 4*cap
    u = crossing(R(0), M*m, R(".975"), R(".019"), R(".021"))
    v, w, z = R(".02")/mark, R("1.06")/silent, R(".15")/error
    # MARK ends before the probe FIRE. ERROR starts after pulse expiry
    # and finishes before the next delivery or the probe's reopening.
    assert u+v < EARLY < LATE < 1 < u+v+w < u+v+w+z < R("1.255")
    sensor = (M*m*a*I(10-a, u)
              + (10*u).exp()*LM*mark*I(10-LM*mark, v)
              + (10*(u+v)).exp()*R(".8")*LS*silent*I(10-LS*silent, w))
    drain = (10*(u+v+w)).exp()*R(".1")*LE*error*I(10-LE*error, z)
    # During the first ERROR the gain moves at eight times the drain.
    return Port(g*a*I(10-a, R(1)) + sensor + 9*drain, sensor + drain)


def probe(t):
    """Return FIRE age l(t), l'(t), main work F(t), and F'(t)."""
    assert LEFT <= t <= RIGHT
    initial = c*(1+(t/2).exp())
    age = crossing(initial, G, R(".9"), EARLY, LATE)
    drive = G*a*(-a*age).exp()
    slope = -c*((t-age)/2).exp()/2/(drive-R(".45"))
    work = R(30).exp()*(G*a*I(10-a, age) + (10*age).exp()*D)
    derivative = (30+10*age).exp()*(drive+10*D)*slope
    assert R(".03") < -slope < R(".05") and derivative < -R("1e66")
    return age, slope, work, derivative


def S(t, first, second):
    """Weighted work excluding the common, fixed A+C auxiliary cost."""
    return probe(t)[2] + first.j + (10*t).exp()*second.j


def bounds():
    # At most one active pulse per port. E cannot cross 50 downwards.
    power = (3*4*HIGH + 3*M*HIGH + 1)*a + R("1.1") + HIGH*(R("4.5")*LM + R("2.4")*LE)
    assert power < 242 < 10*50
    # Both outer pulses together add at most their integrated drives.
    assert R(".1") + 2*g*R(".75") < 1
    assert M*HIGH*h(R(".019")) < R(".975") < M*LOW*h(R(".021"))
    assert R(".021") + R(".02")/LOW < EARLY
    assert 1 < R(".019") + R("1.08")/HIGH
    assert RIGHT + R(".021") + R("1.23")/LOW < 3
    assert R(".021") + R("1.23")/LOW < R("1.255") < EARLY + 1 + slow
    assert 3 + LATE + 1 + slow < 17
    # At the cut all modes are READY, q=.1, all m=.025, no currents,
    # b=.08, gains (learned, 1.2, learned). Only E can depend on order.
    # Charge increases with t. The two extreme tests bracket every FIRE.
    assert c*(1+(RIGHT/2).exp())*(-EARLY/2).exp() + G*h(EARLY) < R(".894")
    assert c*(1+(LEFT/2).exp())*(-LATE/2).exp() + G*h(LATE) > R(".907")
    for t in (LEFT, RIGHT):
        age, slope, _, derivative = probe(t)
        print(f"t={t}  FIRE age={age:.10f}  l'={slope:.10f}  F'={derivative:.6e}")
    lower = c*((LEFT-LATE)/2).exp()/2/(G*a*(-a*EARLY).exp()-R(".45"))
    upper = c*((RIGHT-EARLY)/2).exp()/2/(G*a*(-a*LATE).exp()-R(".45"))
    assert R(".03") < lower < upper < R(".05")
    assert (30+10*EARLY).exp()*10*D*lower > R("1e66")
    # Even bounding a single first pulse by the WHOLE power budget,
    # its shifted derivative cannot change the sign of S'.
    j_bound = power*I(R(10), R("1.255"))
    assert 10*(10*RIGHT).exp()*j_bound < R("1e11")
    corners = [port(*f) for f in product((LOW, HIGH), repeat=5)]
    costs = [p.j for p in corners]
    assert all(0 < p.probe < p.j < j_bound for p in corners)
    print(f"{len(corners)} per-port corners  J range [{min(costs):.5f}, {max(costs):.5f}]")
    return corners[0], corners[-1]


def check():
    with localcontext() as context:
        context.prec = PRECISION
        A, B = bounds()
        # Matching makes the two expressions identical term by term,
        # even if the two inactive gain caps differ.
        left, right, C = port(cap=LOW), port(cap=HIGH), port()
        assert left == right == C
        assert S(MID, left, right) == S(MID, right, left)
        target = S(MID, A, B)
        common = R(30).exp()*(A.probe+C.probe)
        deficit = R(-170).exp()*(target+common)
        assert 0 < deficit < 50
        difference = S(MID, B, A) - target
        direct = ((10*MID).exp()-1)*(A.j-B.j)
        assert difference > 0 and abs(difference-direct) < R("1e-88")
        print(f"t={MID}  matched delta S=0  mismatched S(BA)-S(AB)={difference:.10e}")
        print(f"AB  100-E(17)={deficit:.10e}  same-gap E(AB)-E(BA)={R(-170).exp()*difference:.10e}")

        # S_BA is continuous and strictly decreasing. Locate its unique
        # intersection with S_AB(MID), keeping the named probe A+C fixed.
        assert S(LEFT, B, A) > target > S(RIGHT, B, A)
        t = MID
        for _ in range(2):
            derivative = probe(t)[3] + 10*(10*t).exp()*A.j
            t -= (S(t, B, A)-target)/derivative
        # Quantize deliberately. Bracket by one decimal step on each side
        # and normalize by the original small mismatch, never by S itself.
        step = R("1e-130")
        t = t.quantize(step)
        assert R("1e-63") < t-MID < R("2e-63")
        assert S(t-step, B, A) > target > S(t+step, B, A)
        residual = abs(S(t, B, A)-target)/difference
        assert residual < R("1e-66")
        print(f"BA gap shift={t-MID:+.12e}  |residual|/|original delta S|={residual:.6e}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
