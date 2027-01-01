"""When does a return carry its history? Exact gap checks and native simulations.

Python 3.10+. With --cell, supply the existing cell.py from the repository.
The optional simulator needs NumPy and SciPy. No network access is used.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import exp, log
from pathlib import Path
from runpy import run_path

D, B = Q(1, 5), Q(1, 10)
A = log(4)
G = 0.30 * exp(1.8)
T = 1 + log(2.5)/0.18
MID = 11.3


def h(t):
    return A/(A-.5)*(exp(-t/2)-exp(-A*t))


def root():
    lo, hi = 0., 1.
    for _ in range(60):
        m = (lo+hi)/2
        if G*h(m) < .9:
            lo = m
        else:
            hi = m
    return hi


LAT = root()


def aim(gap, c):
    """Desired unsigned gap before the two independent disturbances."""
    goal = 0 if gap < B+c else D+2*c
    return gap + max(-2*c, min(2*c, goal-gap))


def horizon(r, eps):
    """Last guaranteed index. Index zero is the exactly prepared pair."""
    if r >= eps:
        return None
    t = (B-r)/(2*(eps-r))
    return (t.numerator-1)//t.denominator


def audit(r, eps):
    """Rational interval endpoints for feedback and a matching converse."""
    assert min(r, eps) >= 0 and r+eps <= B
    c = min(r, eps)
    m = horizon(r, eps)
    if m is None:
        # Whole invariant bands, with exact reset to their centres.
        for lo, hi, to in ((0, 2*eps, 0), (D, D+4*eps, D+2*eps)):
            assert aim(lo, c) == aim(hi, c) == to
            assert lo == max(0, to-2*eps) and hi == to+2*eps
        assert 2*eps < B+c < D
        return

    a = eps-r
    low, left, right = Q(0), D, D
    for k in range(1, m+1):
        # aim is nondecreasing on either side of the decision point.
        low = aim(low, c)+2*eps
        left = aim(left, c)-2*eps
        right = aim(right, c)+2*eps
        assert low == 2*r+2*k*a and left == D-2*k*a
        assert right == D+4*r+2*k*a < Q(45, 100)
        assert low < B+c < left
        assert left-low == D-2*r-4*k*a > 0
    n = m+1
    d = (B-r)/n
    assert 0 < d <= 2*a and 2*r+d <= 2*eps
    assert 2*r+n*d == D-n*d == B+r
    # From a tie either sign can be used to reach absolute value 2r+d.
    # At every later step cancel each control and add or subtract d/2.
    for move in (-2*r, 0, 2*r):
        assert abs(2*r+d-abs(move)) <= 2*eps
        assert max(abs(move-d), abs(move+d)) <= 2*eps


def analytic():
    assert .04 < LAT < 1 and abs(G*h(LAT)-.9) < 1e-14
    assert T < 6.10 and 11.2-.45 > T and LAT+T > 1.25
    # Just after the first expiry the trailing pulse has age 0.80.
    assert A*exp(-A*.8) < .5*(h(1)+h(.8))
    assert .815*(h(1)+h(.8)) < .9 < .815*2*h(1)
    print(f"Return gain {G:.9f}   latency {LAT:.9f}   closure {T:.9f}")
    print(f"Mean period {MID+LAT:.9f}   shortest common closure for gap .2 {T-.2:.9f}")
    print("Probe gain .815, peak excesses", *(f"{.815*(h(1)+h(1-d)):.9f}" for d in (0, .2)))
    tested = 0
    for i in range(101):
        for j in range(101-i):
            audit(Q(i, 1000), Q(j, 1000))
            tested += 1
    assert tested == 5151
    print(tested, "rational budget pairs, invariant regions or all steps to ambiguity")
    print("Per-link noise .010, last guaranteed index after preparation")
    for i in (0, 5, 9, 10):
        m = horizon(Q(i, 1000), Q(1, 100))
        print(f"r={i/1000:.3f}   {m if m is not None else 'unbounded'}")


def probe(Cell, skew, gain=.815):
    # A fresh downstream cell observes just one pair. Its output never feeds back.
    read = Cell([log(gain), log(gain), log(.3)])
    read.deliver(0, 0.)
    read.deliver(1, skew)
    read.run_to(3.)
    assert read.minE > 0 and len(read.fires) <= 1
    return bool(read.fires)


def run(Cell, bit, mode, steps=12, implant=None):
    """Native pulse dynamics. The link rules below are extra assumptions."""
    pair = [Cell([log(.3), log(.3), log(4)]) for _ in range(2)]

    def send(port, times, fire):
        assert min(times) > max(c.t for c in pair)-1e-8
        for c, t in zip(pair, times):
            before = len(c.fires)
            c.deliver(port, t)
            assert abs(c.t-t) < 1e-8
            c.run_to(t+2)
            assert len(c.fires) == before+fire and c.minE > 0
        if fire:
            return tuple(c.fires[-1] for c in pair)

    for k in range(4):
        t = 30.*k
        f = send(2, (t, t), True)
        assert abs(f[0]-f[1]) < 1e-8
        if k < 3:
            send(0, (f[1]+MID, f[0]+MID), False)
            for c in pair:
                assert abs(exp(c.z[0])-.3*exp(.6*(k+1))) < 1e-7
    first = f[0]
    # The first exchange alone writes the timing difference.
    times = (f[1]+MID-.1*bit, f[0]+MID+.1*bit)
    gaps, centres = [], []
    for k in range(steps+1):
        f = send(0, times, True)
        for t, t0, c in zip(f, times, pair):
            assert abs(t-t0-LAT) < 1e-6
            assert c.P != 0 and c.minE > 0
            assert abs(c.b-.18) < 1e-7 and abs(exp(c.z[0])-G) < 1e-7
        centre = sum(f)/2
        x = f[1]-f[0]
        gap = abs(x)
        assert gap < .451 and abs(centre-first-(k+1)*(MID+LAT)) < 1e-5
        centres.append(centre-first)
        gaps.append(gap)
        # A balanced delay correction uses only the present firing times.
        # The adversary below can choose different errors for different runs.
        corrected = mode in ('repair', 'implant')
        c = Q(1, 100) if corrected else Q(0)
        step = float(aim(Q(str(gap)), c))-gap
        sigma = 1 if x >= 0 else -1
        u = -sigma*step/2
        assert abs(u) <= float(c)+1e-10
        # Push low gaps up, high gaps down. Stop at contact in the passive run.
        err = 0.
        if mode == 'repair' or (mode == 'meet' and k < 5):
            err = -sigma*.01*(1-2*bit)
        times = (f[1]+MID-u-err, f[0]+MID+u+err)
        if k == 0 and mode == 'implant':
            # Retiming during the common closure, outside the noise budget.
            assert bit == 0 and implant is not None
            for cell in pair:
                cell.run_to(centre+2.5)
                assert cell.P != 0
            times = (centre+MID+implant/2, centre+MID-implant/2)
        # At this later cut both cells have recovered, before either arrival.
        for cell in pair:
            cell.run_to(centre+7)
            assert cell.P == 0 and all(a == 0 for a in cell.H)
            assert all(p is None for p in cell.pulse)
            assert abs(cell.y[0]-.1) < 1e-8 and cell.minE > 0
            last = [t for t, name, _ in cell.log if name == 'REOPEN'][-1]
            assert abs(last-cell.fires[-1]-T) < 1e-6
        if k == 0 and mode == 'exchange':
            # Swap the outstanding due dates across the two runs only once.
            # The two unperturbed centroids agree. Keep the cells intact.
            times = (centre+MID+.1*(1-bit), centre+MID-.1*(1-bit))
    for c in pair:
        assert len(c.fires) == 4+steps+1
    return gaps, centres


def native(path):
    Cell = run_path(str(path))['Cell']
    for d, yes in [(0, True), (.2, False)]:
        assert probe(Cell, d) == yes
    for threshold in (.1, .11, .15):
        gain = .9/(h(1)+h(1-threshold))
        for d in (0., threshold-.001, threshold+.001, .2, .30, .45):
            assert probe(Cell, d, gain) == (d < threshold)
    print("20 fresh-cell probe checks, ties excluded")
    for mode in ('passive', 'exchange', 'meet', 'repair'):
        (lo, ml), (hi, mh) = [run(Cell, b, mode) for b in (0, 1)]
        assert max(abs(a-b) for a, b in zip(ml, mh)) < 1e-5
        assert len(lo) == len(hi) == 13
        for k, (l, h_) in enumerate(zip(lo, hi)):
            expected = (0., .2)
            if mode == 'exchange' and k:
                expected = (.2, 0.)
            if mode == 'meet':
                delta = .02*min(k, 5)
                expected = (delta, .2-delta)
            if mode == 'repair' and k:
                expected = (.02, .2)
            assert max(abs(l-expected[0]), abs(h_-expected[1])) < 1e-5
        print(f"{mode:9} gaps at k=0, 1, 4, 5, 12   " +
              "  ".join(f"{lo[k]:.2f}/{hi[k]:.2f}" for k in (0, 1, 4, 5, 12)))
    for seed in (.109, .111):
        ys, ms = run(Cell, 0, 'implant', implant=seed)
        assert abs(ys[0]) < 1e-6 and abs(ys[1]-seed) < 1e-6
        assert max(abs(a-b) for a, b in zip(ms, ml)) < 1e-5
        for k in range(1, 13):
            expected = max(0., seed-.02*(k-1)) if seed < .11 else min(.22, seed+.02*(k-1))
            assert abs(ys[k]-expected) < 1e-5
        print("Implant, k=1 through 7  " + "  ".join(f"{y:.3f}" for y in ys[1:8]))
    print("10 native runs, 13 return pairs each, 260 post-launch firings")
    print("Gains and recovery checked without clamping. The repair rule acts on links.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cell', type=Path, help='path to the repository simulator cell.py')
    args = parser.parse_args()
    analytic()
    if args.cell:
        native(args.cell)
