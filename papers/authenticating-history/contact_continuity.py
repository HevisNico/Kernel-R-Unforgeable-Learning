"""Four interleaved R loops. Python 3.10+. Add --cell for the ODE checks."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from math import exp, log
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
CELL = HERE.parents[1] / "learning-manufacture/dichotomy/read-at-entry/cell.py"
D, E = 1.95, .004
A, K = log(4), .5
R = A-K
F = .666573250880783
P = D+F
H = P/4
N = 6


def certify():
    """Strict comparisons use outward-rounded rationals from the existing library."""
    lib = run_path(str(HERE / "read_bounds.py"))
    B, ex, root, h, a, drain = (lib[n] for n in ("Box", "exp", "root", "h", "a", "D"))
    k, half, g = B(".5"), B(".5"), B("1.8")
    r, d, e = a-k, B("1.95"), B(".004")
    assert ex(r).hi < (2*a).lo  # h increases on [0,1]
    f = root(lambda t: h(t)-half, ".66657325088078", ".66657325088079")
    c = 1+drain/B(".98")
    c.inside("1.93499", "1.935")
    assert c.hi < d.lo and (c+f).lo > Q("2.51")
    assert (f+1+drain/B(".08")).hi < 14
    assert (B(".975")/h(".02")).hi < 37
    assert (half-h(".02")).lo > (a*B(".34")).hi
    assert (a/4).lo > (k*half).hi
    assert (g*h(1)).lo > Q(".9")
    p, phase = d+f, (d+f)/4
    (p/3-f).inside(".2056178", ".2056179")
    overlap = f-phase-e
    overlap.inside(".00842993", ".00842994")
    assert e.hi < phase.lo and (f+e).hi < 1

    def residual(gap, slip):
        return a/r*ex(-r*f)*(1-ex(-r*gap))-ex(k*(f+slip))*(h(f+slip)-half)

    gap = root(lambda x: residual(x, e), ".0021757493450", ".0021757493453")
    assert gap.hi < overlap.lo
    assert gap.hi < e.lo
    # Tangent at zero of the concave bound on integrated loss.
    assert r.hi < (a*ex(k*f)/2).lo
    loss = 1-ex(a*f)/(4*a)
    loss.inside(".54563", ".54564")
    assert (1-ex(a*(f+e))/(4*a)).lo > 0
    (4*loss*e).inside(".0087302", ".0087303")
    print("Rational enclosures")
    print("f in (0.66657325088078, 0.66657325088079), recovery in (1.93499, 1.935)")
    print("Three-loop clean gap > 0.2056178, four-loop overlap > 0.00842993")
    print("Supremum of a blank interval in (0.0021757493450, 0.0021757493453)")
    print("Total missing transmission < 0.008731 for any positive cycle count")

    # An explicit loss near the end of the last pulse, full transmission elsewhere.
    # After the gap the weighted excess over threshold increases up to age 1.
    start = f-B(".00001")
    for length, left, right in ((".002175", ".00399865", ".00399866"),
                                (".002176", ".00400049", ".00400050")):
        miss = a/r*ex(-r*start)*(1-ex(-r*B(length)))
        assert (start+B(length)).hi < (f+B(left)).lo
        root(lambda j: ex(k*(f+j))*(h(f+j)-half)-miss, left, right)
        print(f"Last pulse, blank {length}: slip in ({left}, {right})")

    # Optional attachment to the two-write experiment. Times local to its release.
    final = 3*phase+5*p+f-f-1+B(0, ".004")
    final.inside("14.045", "14.050")
    cap_recovery = 1+drain/B("1.10")
    driver = B(".3")*ex("1.8")
    assert (driver*h(".65")).hi < Q(".9") < (driver*h(".66")).lo
    second = B("11.295", "11.305")+B(".65", ".66")
    assert (second+B("1.60")).hi < Q("13.57")
    reopening = second+cap_recovery
    assert reopening.lo > Q("13.77799")
    assert (12*a*(B("13.82")-reopening)).hi < Q(".9")
    end = second+B("1.85")
    assert end.hi < Q("13.82") and (end+B("1.08")).lo > Q("14.85")
    assert final.lo > end.hi and final.hi < Q("14.85")
    print("Sixth-round decision in (14.045, 14.050) relative to delayed release")


def close(got, expected, tolerance=4e-8):
    assert abs(got-expected) < tolerance, (got, expected)


def triple(c, t):
    for port in range(3):
        c.deliver(port, t)


def prepare(Cell):
    c = Cell([log(v) for v in (.3, 1.2, .3)])
    for i in range(3):
        t = 14.*i
        triple(c, t)
        triple(c, t+1.26)
        c.run_to(t+13.5)
        assert len(c.fires) == i+1 and not c.P and not any(c.H)
        close(c.fires[-1]-t, F)
        close(c.b, .08+.30*(i+1))
        for z, g in zip(c.z, (.3, 1.2, .3)):
            close(exp(z), g)
    return c


def instrument(Cell):
    # Only the input transducer is added. The ODE and event handlers are inherited.
    class ThroughAperture(Cell):
        transmission = 1.

        def p(self, i, t):
            return self.transmission*super().p(i, t)

    return ThroughAperture


def loop(proto, lane, blanks, count=N):
    c = deepcopy(proto)
    origin = 42.
    arrival = origin+lane*H
    slips = []
    for n in range(count):
        assert not c.P and not any(c.H)
        triple(c, arrival)
        until = arrival+1.02
        boundaries = sorted({origin+b for pair in blanks for b in pair
                             if arrival < origin+b < until})
        for stop in boundaries+[until]:
            mid = (c.t+stop)/2-origin
            c.transmission = 0. if any(l <= mid < r for l, r in blanks) else 1.
            c.run_to(stop)
        assert c.minE > 0
        if len(c.fires) == 3+n:
            return None
        assert len(c.fires) == 4+n
        fired = c.fires[-1]
        slip = fired-arrival-F
        assert slip >= -4e-8
        slips.append(slip)
        arrival = fired+D
        c.run_to(arrival)
        assert not c.P and not any(c.H)
        close(c.b, .98)
        for z, g in zip(c.z, (.3, 1.2, .3)):
            close(exp(z), g)
    total = fired-origin-(lane*H+(count-1)*P+F)
    close(total, sum(slips))
    return total


def serial(Cell, start, blank):
    """Fresh, unprepared cells. There is only one stimulus per stage."""
    time = 0.
    for n in range(N):
        c = Cell([log(v) for v in (.3, 1.2, .3)])
        triple(c, 0.)
        if n == N-1:
            c.run_to(start)
            c.transmission = 0.
            c.run_to(start+blank)
            c.transmission = 1.
        c.run_to(1.02)
        assert len(c.fires) == 1
        time += c.fires[0]+D
    return time-N*P


def pulse_controls(Cell):
    rc = run_path(str(HERE / "random_contact.py"))
    proto = rc["prepared"](Cell)
    # Both orientations, including the two endpoints.
    tested = 0
    for s in (-1, 1):
        for x in (-.010, -.005, 0., .005, .010):
            for intervention in (False, True):
                pair = [deepcopy(proto), deepcopy(proto)]
                origin = 210.
                for t, skew in ((origin+1, .010*s), (origin+11.3, x)):
                    for i, c in zip((-1, 1), pair):
                        c.deliver(2, t+i*skew/2)
                        c.run_to(t+.75)
                    f, g = [c.fires[-1] for c in pair]
                    for c, other in zip(pair, (g, f)):
                        c.deliver(1, other+.6)
                for c, target in zip(pair, rc["gains"](.010*s, x)):
                    cut = origin+13.57
                    c.run_to(cut)
                    assert all(t is None for t in c.pulse)
                    if intervention:
                        triple(c, cut)
                    for t in (13.82, 3*H+5*P-1, 14.85):
                        c.run_to(origin+t)
                        close(exp(c.z[1]), target)
                        assert c.minE > 0
                tested += 1
    print(f"Original cell.py, delayed two-write pair: {tested} quiet or full-input trials")


def simulate():
    Cell = run_path(str(CELL))["Cell"]
    base = prepare(instrument(Cell))
    for j in range(4):
        close(loop(base, j, []), 0)
    print("Aperture extension: 4 clean loops, 6 returns each")
    # Blanks at the end of the last integration touch no other scoring interval.
    at = 3*H+(N-1)*P+F-.00001
    for length, expected in ((.002175, .00399865363), (.002176, .00400049786)):
        times = [loop(base, j, [(at, at+length)]) for j in range(4)]
        for t in times[:3]:
            close(t, 0)
        close(times[3], expected)
        close(serial(instrument(Cell), F-.00001, length), expected)
        assert (max(times) <= E) == (length == .002175)
        print(f"Feedback and serial, blank {length:.6f}: {'pass' if max(times) <= E else 'refuse'}")
    # A full initial loss has no successor. Small delays add across returns.
    assert loop(base, 0, [(0., 1.)]) is None
    blanks = [(n*P+.3, n*P+.30020) for n in range(N)]
    first = loop(base, 0, blanks, 1)
    total = loop(base, 0, blanks)
    assert 0 < first < total < E
    print("No restart after loss. Six small interruptions accumulate.")
    pulse_controls(Cell)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--cell", action="store_true", help="run the repository ODE checks")
    args = ap.parse_args()
    certify()
    if args.cell:
        simulate()
