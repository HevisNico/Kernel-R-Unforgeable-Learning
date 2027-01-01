"""Two reciprocal cells. Check the launch count and optionally run the native ODE."""

from argparse import ArgumentParser
from math import ceil, exp, log
from pathlib import Path
from runpy import run_path

from onset import B0, DB, LONG, SHORT, h, reopen

THRESHOLD = 0.9/h(1)
DOSE = 0.6
STARTS = (0.1, 0.3, 0.75, 1.5)
SPACING = 30
ECHOES = 24


def count(g):
    """The first launch that must sustain activity, excluding threshold ties."""
    assert 0 < g < THRESHOLD
    m = ceil(log(THRESHOLD/g)/DOSE)
    last = g*exp(m*DOSE)
    assert last*exp(-DOSE) < THRESHOLD-1e-8
    assert THRESHOLD+1e-8 < last < 4
    return m+1, last


def latency(g):
    lo, hi = 0.0, 1.0
    assert g*h(hi) > 0.9
    for _ in range(50):
        mid = (lo+hi)/2
        if g*h(mid) < 0.9:
            lo = mid
        else:
            hi = mid
    return hi


def crossing_age(last):
    """Age of the last missed pulse when its port reaches the critical gain."""
    increment = log(THRESHOLD/(last*exp(-DOSE)))
    assert 0 < increment < DOSE
    u = -log(1-increment/0.8)/(log(4)/0.15)
    assert 0 < u < 0.15
    return 1.10+u


def analytic():
    # The first return writes a full protected MARK and a full exposed ERROR.
    for d in (SHORT, LONG):
        assert d+0.04 < reopen((d,)) < d+1.10
    assert 1 + log(2.5)/(B0+DB) < SHORT-1
    assert 1 + log(2.5)/1.1 - (LONG-SHORT) > 1
    residual = 0.9*exp(-0.5*(SPACING-1-LONG-1))
    assert residual + 4*h(0.04) < 0.9 < 4*h(1)
    assert THRESHOLD*exp(DOSE) < 4
    print(f"One-pulse threshold {THRESHOLD:.9f}")
    print("Start   misses   launch   relay gain   latency from rest")
    for g, expected in zip(STARTS, (6, 4, 3, 2)):
        n, last = count(g)
        assert n == expected
        print(f"{g:5.2f}   {n-1:6d}   {n:6d}   {last:10.7f}   {latency(last):.7f}")
    age = crossing_age(count(0.3)[1])
    print(f"Start 0.30 reaches the critical gain at pulse age {age:.7f} on miss 3")


def run_pair(Cell, g, delays, freeze_after=None, withhold=False):
    """Fixed directional delays. Inspect every firing before sending the next pair."""
    n, last = count(g)
    pair = [Cell([log(g), log(g), log(4)]) for _ in range(2)]
    doses = n-1 if freeze_after is None else freeze_after
    assert 0 <= doses < n
    assert not withhold or freeze_after == n-1

    def send(port, times, check_crossing=False):
        # The next delivery is always later than both end times in these tests.
        # No outside signal enters after the successful launch.
        assert min(times) >= max(c.t for c in pair)
        assert max(times)-min(times)+2 < SHORT
        for c, t in zip(pair, times):
            c.deliver(port, t)
            assert abs(c.t-t) < 1e-8
            if check_crossing:
                c.run_to(t+crossing_age(last))
                assert c.pulse[0] is None
                assert abs(exp(c.z[0])-THRESHOLD) < 1e-7
            c.run_to(t+2)
            assert c.minE > 0

    def check_gain(expected):
        for c in pair:
            assert abs(exp(c.z[0])-expected) < 1e-7
            assert abs(c.b-(B0+DB)) < 1e-7

    for j in range(n):
        start = SPACING*j
        if j == freeze_after:
            for c in pair:
                c.zcap[0] = True  # disable only further return gain updates
        if j == n-1 and withhold:
            # Every earlier emission was delivered once. No link is occupied.
            for c in pair:
                c.run_to(start+300)
                assert len(c.fires) == j and c.minE > 0
            check_gain(last)
            return
        send(2, (start, start))
        assert all(len(c.fires) == j+1 and 0.04 < c.fires[-1]-start < 1 for c in pair)
        times = [pair[1-i].fires[-1]+delays[i] for i in range(2)]
        if j+1 == n and doses == n-1:
            break
        send(0, times, check_crossing=(j+2 == n and doses == n-1))
        for c in pair:
            c.run_to(start+SPACING)
            assert len(c.fires) == j+1 and c.minE > 0
        check_gain(g*exp(min(j+1, doses)*DOSE))
    else:
        assert doses < n-1
        return

    lag = latency(last)
    for k in range(ECHOES):
        send(0, times)
        for c, t in zip(pair, times):
            assert len(c.fires) == n+k+1
            assert abs(c.fires[-1]-t-lag) < 1e-6
        if delays[0] == delays[1]:
            assert abs(pair[0].fires[-1]-pair[1].fires[-1]) < 1e-8
        check_gain(last)
        times = [pair[1-i].fires[-1]+delays[i] for i in range(2)]


def native():
    root = Path(__file__).resolve().parents[2]
    Cell = run_path(str(root/"learning-manufacture/dichotomy/read-at-entry/cell.py"))["Cell"]
    for g in STARTS:
        for delays in ((SHORT, SHORT), (LONG, LONG), (SHORT, LONG)):
            run_pair(Cell, g, delays)
        run_pair(Cell, g, (SHORT, LONG), freeze_after=0)
    print(f"4 starts, 3 delay pairs, {ECHOES} native returns per cell after launch")
    print("No gain or recovery drift over these returns")
    print("With return gains frozen, no relay through the predicted launch in 4 controls")
    for doses, withhold in ((2, False), (3, True), (3, False)):
        run_pair(Cell, 0.30, (SHORT, LONG), freeze_after=doses, withhold=withhold)
    print("Start 0.30, freeze after 2 misses, no relay on launches 3 or 4")
    print("Freeze after 3 misses, omit launch 4, no firing for 300 more time units")
    print(f"Same freeze, supply launch 4, {ECHOES} returns per cell checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true", help="also use cell.py with NumPy and SciPy")
    args = parser.parse_args()
    analytic()
    if args.native:
        native()
