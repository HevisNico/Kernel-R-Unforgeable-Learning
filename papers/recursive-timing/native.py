"""Finite triangle runs with the repository's event-driven cell simulator."""

from math import exp, log
from pathlib import Path
from random import Random
from runpy import run_path

from onset import B0, CHOICES, DB, G, SHORT, pairs, response, routes

ROOT = Path(__file__).resolve().parents[2]
Cell = run_path(str(ROOT / "learning-manufacture/dichotomy/read-at-entry/cell.py"))["Cell"]


def check_exchange(cells, bits, freeze_b, freeze_z, freeze_at):
    # Times in response() are relative to the first firing. Compare at
    # t = 15, after the first ERROR sections and before the next deliveries.
    first = cells[0].fires[0]
    for c, ds in zip(cells, pairs(bits)):
        assert abs(c.fires[0]-first) < 1e-8
        r, _, f = response(ds, writes=() if freeze_b else ds)
        first_open = next(t for t, k, _ in c.log if k == "REOPEN")
        assert abs(first_open-first-r) < 1e-6
        assert abs(c.b-(B0 if freeze_b else B0+2*DB)) < 1e-7
        assert len(c.fires) == 1 + (f is not None)
        if f is not None:
            assert abs(c.fires[1]-first-f) < 1e-6
        # When b is fixed, early ERROR sections end before reopening.
        assert all(d+1.25 < r or d+1.10 > r for d in ds)
        expected = []
        for d in ds:
            dose = 0.0
            if not freeze_z and f is None and d+1.10 > r:
                dt = 0.15 if freeze_at is None else min(0.15, max(0., freeze_at-d-1.10))
                dose = 0.8*(1-exp(-log(4)*dt/0.15))
            expected.append(G*exp(dose))
        expected.sort()
        actual = sorted(map(exp, c.z[:2]))
        assert all(abs(g-w) < 1e-6 for g, w in zip(actual, expected))


def network(bits, freeze_b=False, freeze_z=False, cut=False, seed=175, retry=None,
            freeze_at=None):
    """Prescribe the routing at each launch. Sample subsequent choices locally."""
    cells = [Cell([log(G), log(G), log(4)], b=B0) for _ in range(3)]
    queue = [(0.0, i, 2) for i in range(3)]
    used = [0]*3
    rng = [Random(3*seed+i) for i in range(3)]
    for c in cells:
        # The cap flags suppress writes without changing the initial values.
        if freeze_b:
            c.bcap = True
        if freeze_z:
            c.zcap = [True]*3

    # These blocks only schedule deliveries. No pulse can arrive in the
    # block in which it was emitted. Each cell locates its own crossings.
    assert 5 < SHORT
    horizon = 45 if retry is None else 75
    if freeze_at is not None:
        # Only the early ERROR window, measured from the first emission.
        assert 12.30 <= freeze_at <= 12.45 and retry is None and not freeze_z
        horizon = 90
    for end in range(5, horizon+1, 5):
        old, queue = sorted(queue), []
        for t, j, port in old:
            if t > end:
                queue.append((t, j, port))
            else:
                cells[j].deliver(port, t)
                assert abs(cells[j].t-t) < 1e-8
        for i, c in enumerate(cells):
            if end == 15 and freeze_at is not None:
                stop = c.fires[0]+freeze_at
                assert c.t < stop < end
                c.run_to(stop)
                c.zcap = [True]*3
            c.run_to(float(end))
            for f in c.fires[used[i]:]:
                if used[i] == 0:
                    choice = bits[i]
                elif used[i] == 1 and retry is not None:
                    choice = retry[i]
                else:
                    choice = rng[i].randrange(2)
                for j, port, delay in routes(i, choice):
                    assert f+delay > end
                    queue.append((f+delay, j, port))
                used[i] += 1
            assert c.minE > 0
        if end == 15:
            check_exchange(cells, bits, freeze_b, freeze_z, freeze_at)
            assert len(queue) == 2*(sum(used)-3)
            if cut:
                # A single interruption. No further transmissions are blocked.
                queue.clear()
        if end == 30 and retry is not None:
            assert used == [1, 1, 1] and not queue
            for c in cells:
                # Even the small residual charge above rest is retained.
                assert 0.1 < c.y[0] < 0.101 and abs(c.b-0.28) < 1e-7
                assert all(abs(exp(z)-G*exp(0.6)) < 1e-6 for z in c.z[:2])
            queue = [(30.0, i, 2) for i in range(3)]
    launch = int(retry is not None)
    first = cells[0].fires[launch]
    if retry is not None:
        assert 30 < first < 31 and queue
        for c in cells:
            assert abs(c.fires[1]-first) < 1e-8
            assert len(c.fires) == 5
            assert all(11*k < t-first < 13*k for k, t in enumerate(c.fires[2:], 1))
    return sorted(t-first for c in cells for t in c.fires[launch+1:])


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Triangle runs to t = 45 from launch, later choices sampled with seed 175")
    print("First routing   subsequent firings relative to the common first firing")
    for bits in CHOICES:
        times = network(bits)
        active = len(set(bits)) == 2
        if active:
            assert len(times) >= 3 and 12 < times[0] < 13 and 23 < times[1] < times[2] < 25
        else:
            assert not times
        dates = " ".join(f"{t:.5f}" for t in times)
        print("".join(map(str, bits)), " " * 10, dates or "silent")
        assert not network(bits, freeze_b=True)
        for intervention in (dict(freeze_z=True), dict(cut=True)):
            reduced = network(bits, **intervention)
            assert len(reduced) == int(active)
            if active:
                assert abs(reduced[0]-times[0]) < 1e-6
    print("All eight routings checked under three interventions")
    print("Holding b fixed suppresses every new firing")
    print("Holding gains fixed or clearing the links once at t = 15 leaves at most one")
    print("Second launch at t = 30 without reset, runs to t = 75")
    for bits in [(0, 0, 0), (1, 1, 1)]:
        runs = [network(bits, retry=retry) for retry in CHOICES]
        assert all(len(times) == 9 for times in runs)
        first = [times[0] for times in runs]
        print("".join(map(str, bits)), "  8/8 with nine new firings, first delay"
              f" {min(first):.5f} to {max(first):.5f}")


if __name__ == "__main__":
    main()
