"""Exercise the merged network with the original event solver, no clock input."""
import math
from random import Random
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from burst import COLLECTOR, compile_bursts
from front import build
from simulate import Cell, nominal, hfun


def measured_gain(index, port):
    # Fixed endpoint sample independent of the stimulus.
    return 4 * (1.003 if (index + port) % 2 else .997)


def prepare(j, node, rng):
    p = nominal()
    g = .9 / hfun(1, p["a"], p["kappa"])
    centers = {"and": [.8*g]*2, "reg": [1.2, 4.], "filter": [.57*g]*2,
               "align": [.925*g]*2, "merge": [4.]*2,
               **{kind: [gain]*2 for kind, gain, _ in COLLECTOR}}[node.kind]

    def factor():
        return rng.choice((.997, 1.003))

    for name in ("M", "Lm", "Ls", "Le"):
        p[name] = [v*factor() for v in p[name]]
    for i in range(len(node.links)):
        if node.kind == "merge":
            p["C"][i] = p["g0"][i] = measured_gain(j, i)
        else:
            cap = 4. if i == 0 and node.kind == "reg" else centers[i]
            p["C"][i] = cap*factor()
            p["g0"][i] = min(p["C"][i], centers[i]*factor())
    return Cell(p, list(map(math.log, p["g0"])), b=rng.choice((.08, 1.1)))


def exercise(policy, n, events, seed):
    rng = Random(seed)
    net = compile_bursts(n, policy, port_gain=measured_gain)
    cells = [prepare(i, node, rng) for i, node in enumerate(net.cells)]
    boolean = build(n)
    bits = {node.bit: False for node in net.cells if node.kind == "reg"}
    t = 0.
    ticks = 0

    def arrival(link):
        return pulses[link.src] + link.delay + rng.choice((0., link.lag))

    for i, event in enumerate(events):
        t += (1., 24., 30.75, 24.01, 42.)[i] if i < 5 else rng.choice((24., 25.3, 37.))
        assert set(event) <= set(net.inputs)
        after, wanted = boolean.step(bits, set(event))
        pulses = {x: t + (.29 if k % 2 else 0.) for k, x in enumerate(event)}
        # The test groups observations by burst. It never schedules a reference event.
        for j, (desc, cell) in enumerate(zip(net.cells, cells)):
            times = sorted((arrival(w), p) for p, w in enumerate(desc.links) if w.src in pulses)
            if times:
                before = len(cell.fires)
                for u, p in times:
                    assert u >= cell.t, (i, j, u, cell.t)
                    cell.deliver(p, u)
                assert cell.quiesce() and cell.minE >= 50
                emitted = cell.fires[before:]
                assert len(emitted) <= 1, (i, j, emitted)
                if emitted:
                    pulses[j] = emitted[0]
            if desc.kind == "reg":
                dose = cell.z[0] - math.log(cell.Pp["g0"][0])
                assert abs(dose - .6*after[desc.bit]) < 1e-6
        bits = after
        active = {x for x, w in net.data.items() if w.src in pulses}
        keep = policy != "calibrated" or len(event) == 1
        assert active == (set(event) if keep else set())
        assert (net.clock.src in pulses) == bool(active)
        output = {x: arrival(w) for x, w in net.outputs.items() if w.src in pulses}
        assert set(output) == wanted
        if active:
            ticks += 1
            base = pulses[net.clock.src] + net.clock.delay
            for x in active:
                w = net.data[x]
                assert 0 <= pulses[w.src] + w.delay - base <= .29
            assert all(0 <= u - base - net.depth <= .29 for u in output.values())
    print(f"PASS  {policy}: {len(cells)} cells, {len(events)} bursts, {ticks} internal references",
          flush=True)


def tail_test():
    """The late pulse is still active at reopening in every case below."""
    count = 0
    for gap, gain in ((1.490, 4.), (1.609, 3.2), (1.767, 2.8)):
        for first in (gain*.997, gain*1.003):
            for start_q in (.1, .1001):
                p = nominal()
                p["C"] = p["g0"] = [first, gain*1.003, .3]
                cell = Cell(p, list(map(math.log, p["g0"])), b=1.1, q=start_q)
                cell.deliver(0, 0.)
                cell.deliver(1, gap)
                assert cell.quiesce() and len(cell.fires) == 1
                reopen, = [t for t, tag, _ in cell.log if tag == "REOPEN"]
                assert gap < reopen < gap + 1
                count += 1
    print(f"PASS  {count} active tails at reopening, one emission each", flush=True)


def extremes():
    """Two depth-13 paths and a third with the largest child skew.

    Identical sibling subtrees on the full side are represented once. The
    singleton side takes every allowed lag. Also exercise the aligner alone.
    """
    def one(events, gain, q=.1):
        p = nominal()
        p["C"] = p["g0"] = [gain, gain, .3]
        cell = Cell(p, list(map(math.log, p["g0"])), b=1.1, q=q)
        for port, t in enumerate(events):
            cell.deliver(port, t)
        assert cell.quiesce() and cell.minE >= 50
        return cell.fires

    fast = slow = 0.
    for j, (_, gain, _) in enumerate(COLLECTOR):
        if j == 12:
            mixed, = one([fast, slow+.29+.01], gain*1.003)
        fast, = one([fast, fast], gain*1.003)
        slow, = one([slow+.01], gain*.997)
    assert 1.199 < fast < mixed < slow < 2.857

    p = nominal()
    center = .925 * .9 / hfun(1, p["a"], p["kappa"])
    for factor in (.997, 1.003):
        for q in (.1, .1001):
            gain = center*factor
            assert not one([0.], gain, q)
            for gap in (.01, .97, 1.99):
                out, = one([0., gap], gain, q)
                assert .03 < out - gap < .30
    print("PASS  3 depth-13 path cases and 16 alignment cases", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tail_test()
    extremes()
    events = [("a0", "b0", "E", "R", "F"), ("a0",), ("b0",), ("E", "F"),
              ("E",), ("R",), ("F",), ("F",)]
    for i, policy in enumerate(("binary", "calibrated")):
        exercise(policy, 1, events, 1510+i)
