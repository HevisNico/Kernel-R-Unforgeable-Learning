"""Two timings equalise the two late observations of a Kernel R cell.

Python 3.10+, standard library. See native.tex. Port order here is A,C,B.
The tests compare unattenuated work and charge moments. A floating-point
near match is not an exact match. Existence uses the analytic bracket.
"""
from dataclasses import dataclass
from itertools import product
from math import exp, expm1, fsum, isfinite, log
from pathlib import Path
from runpy import run_path

cell = run_path(str(Path(__file__).with_name("first_cell.py")))
a, h, M, lm, ls, le = (cell[n] for n in ("A", "h", "M", "LM", "LS", "LE"))
NOMINAL = (1.0,) * 4
BOX = (0.997, 1.003)
LO, HI = 2.45, 2.55
CENTRE, LAST = 0.25, 2.5


def integral(rate, duration):
    return expm1(rate*duration)/rate if rate else duration


@dataclass(frozen=True)
class Port:
    gain: float
    sensor: float
    work: float  # integral of exp(10t) times all work from this one pulse


def port(g, factors=NOMINAL):
    if g not in (0.3, 1.2) or not all(BOX[0] <= f <= BOX[1] for f in factors):
        raise ValueError("outside the cell family")
    m, l1, l2, l3 = (x*f for x, f in zip((M, lm, ls, le), factors, strict=True))
    lo, hi = 0.019, 0.021
    assert m*h(lo) < 0.975 < m*h(hi)
    for _ in range(52):
        t = (lo+hi)/2
        if m*h(t) < 0.975:
            lo = t
        else:
            hi = t
    mark = (lo+hi)/2
    u, v, w = log(1.25)/l1, log(8)/l2, a/l3
    assert 1.095 < mark+u+v < mark+u+v+w < 1.26
    # The ERROR current drains the sensor and moves z by eight times as much.
    work = fsum((g*a*integral(10-a, 1), m*a*integral(10-a, mark),
                 exp(10*mark)*l1*integral(10-l1, u),
                 exp(10*(mark+u))*0.8*l2*integral(10-l2, v),
                 exp(10*(mark+u+v))*0.9*l3*integral(10-l3, w)))
    assert 70000 < work < 100000
    return Port(g, m, work)


def moments(ports, times):
    """These suffice after all three auxiliary cycles have ended."""
    q = fsum(p.gain*exp(t/2) for p, t in zip(ports, times, strict=True))
    s = fsum(p.work*exp(10*t) for p, t in zip(ports, times, strict=True))
    return q, s


def schedules(ports):
    """Return one A-first and one B-first frame. Solve before the race."""
    if tuple(p.gain for p in ports) != (0.3, 1.2, 0.3):
        raise ValueError("expected A,C,B")
    first = (0.0, CENTRE, LAST)
    q, target = moments(ports, first)

    def alternative(t):
        v = 2*log(exp(CENTRE/2)+(exp(LAST/2)-exp(t/2))/4)
        assert 0.21 < v < 0.29
        return t, v, 0.0

    lo, hi = LO, HI
    assert moments(ports, alternative(lo))[1] < target < moments(ports, alternative(hi))[1]
    for _ in range(55):
        t = (lo+hi)/2
        if moments(ports, alternative(t))[1] < target:
            lo = t
        else:
            hi = t
    second = min((alternative(t) for t in (lo, hi)),
                 key=lambda f: abs(moments(ports, f)[1]-target))
    new_q, new_s = moments(ports, second)
    assert abs(new_q/q-1) < 2e-15 and abs(new_s/target-1) < 1e-14
    return first, second


def sample(ports, times):
    """Two private sensor charges at age .01, before either follow-up."""
    return tuple(0.025 + (p.sensor*h(0.01) if t == 0 else 0)
                 for p, t in zip(ports[::2], times[::2], strict=True))


def late(ports, times, cut=4.0):
    """q, 100-E, gains at the post-merge cut. The rest is fixed."""
    if not isfinite(cut) or cut < 4:
        raise ValueError("premature cut")
    q, s = moments(ports, times)
    return 0.1+h(1)*exp(-(cut-1)/2)*q, exp(-10*cut)*s, tuple(
        p.gain*exp(0.6) for p in ports)


def check():
    assert 1.003*cell["WORK_BOUND"] < 242
    assert 0.1 + 1.5*h(1) < 0.937
    assert 0.1 + (1.5*exp(-1.15/2)+0.3)*h(1) < 0.739
    assert 1.2*exp(0.6) < 4*0.997 and 0.3*exp(0.6) > 0.4
    assert 0.1 + 1.2*h(1) < 1 < 0.1 + 1.2*exp(0.6)*h(1)
    outer = [port(0.3, f) for f in product(BOX, repeat=4)]
    centres = [port(1.2, f) for f in product(BOX, repeat=4)]
    # Caps are inactive over their whole interval, including both endpoints.
    count = 0
    for ports in product(outer, centres, outer):
        left, right = schedules(ports)
        assert sample(ports, left)[0] > 0.51 and sample(ports, right)[1] > 0.51
        q, e, g = late(ports, left)
        q2, e2, g2 = late(ports, right)
        assert abs(q-q2) < 2e-15 and abs(e/e2-1) < 1e-14 and g == g2
        assert 0.4368 < q < 0.4369 and 0 < e < 1
        count += 1
    print(f"Calibration: {count:,} corners in the 12 active fabrication parameters.")
    ports = (outer[0], port(1.2), outer[-1])
    left, right = schedules(ports)
    q, e, gains = late(ports, left)
    print(f"A-first (A,C,B) = {left}. B-first = ({right[0]:.10f}, {right[1]:.10f}, 0).")
    print(f"At 4: q = {q:.10f}, 100-E = {e:.10f}, central gain = {gains[1]:.8f}.")
    rounded = tuple(round(t, 6) for t in right)
    qr, er, _ = late(ports, rounded)
    assert abs(q-qr) > 1e-10 and abs(e-er) > 1e-10
    print(f"Six-decimal timing breaks equality: |dq| = {abs(q-qr):.3e}, |dE| = {abs(e-er):.3e}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
