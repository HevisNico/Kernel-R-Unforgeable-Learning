"""Numerical cross-check of the expanded circuit with the repository's pcell.py."""
import math
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from pcell import Cell, hfun, nominal
from front import build, Front, Gate


def make_cell(node, rng, corner):
    params = nominal()
    g = .9 / hfun(1, params["a"], params["kappa"])
    design = {"or": [4., 4.], "and": [.8*g, .8*g],
              "filter": [.57*g, .57*g], "reg": [1.2, 4.]}
    birth = design[node.kind] + [.3]

    def factor():
        return rng.choice([.997, 1.003]) if corner else 1.

    for name in ("M", "Lm", "Ls", "Le"):
        params[name] = [v * factor() for v in params[name]]
    for i in range(2):
        cap = 4. if node.kind == "reg" and i == 0 else birth[i]
        params["C"][i] = cap * factor()
        birth[i] = min(params["C"][i], birth[i] * factor())
    params["g0"] = birth
    return Cell(params, list(map(math.log, birth)))


def run(n, events, seed, corner):
    rng = random.Random(seed)
    net = build(n)
    nodes, outputs, depth = net.expand()
    physical = [make_cell(node, rng, corner) for node in nodes]
    # Draw independently also for identical source/delay links at different destinations.
    delays = [(link.delay + (rng.choice([0., link.lag]) if corner else 0.))
              for node in nodes for link in (node.x, node.y)]
    out_delay = {x: link.delay + (rng.choice([0., link.lag]) if corner else 0.)
                 for x, link in outputs.items()}
    old = {node.bit: False for node in nodes if node.kind == "reg"}
    emissions = 0
    for frame, event in enumerate(events):
        start = 1. + 24*frame
        expected, target = net.step(old, event)
        pulses = {x: start + (rng.choice([0., .29]) if corner else 0.)
                  for x in sorted(event)}
        pulses["clock"] = start
        for j, (node, cell) in enumerate(zip(nodes, physical)):
            before = len(cell.fires)
            incoming = sorted((pulses[link.src] + delays[2*j + i], i)
                              for i, link in enumerate((node.x, node.y)) if link.src in pulses)
            for t, i in incoming:
                assert t >= cell.t
                cell.deliver(i, t)
            if incoming:
                assert cell.quiesce() and cell.minE >= 50
            fired = cell.fires[before:]
            assert len(fired) <= 1, (frame, j, node, fired)
            if fired:
                pulses[j] = fired[0]
                emissions += 1
            if node.kind == "reg":
                gain_change = cell.z[0] - math.log(cell.Pp["g0"][0])
                assert abs(gain_change - .6 * expected[node.bit]) < 1e-6, (frame, j, gain_change)
        actual = {x: pulses[link.src] + out_delay[x] - start - depth
                  for x, link in outputs.items() if link.src in pulses}
        assert set(actual) == target and all(0 <= t <= .29 for t in actual.values()), (
            frame, actual, target)
        old = expected
    print(f"PASS  n={n}, {'corners' if corner else 'nominal'}, {len(events)} frames, "
          f"{len(nodes)} cells, {emissions} events, register doses and driver sets agree")


def veto_edges():
    """Exercise late expiry versus reopening at the fastest permitted recovery."""
    net = Front(("D", "G"), [Gate("mask", "D", "G")], {"out": 0})
    cells, outputs, depth = net.expand()
    rng = random.Random(149)
    count = 0
    for high in (False, True):
        for d in (None, 0., .30):
            for g in (None, 0., .30):
                # Apply the .67 shift and local lag to D. G is already at its port.
                times = {"clock": 0.}
                if d is not None:
                    times["D"] = d
                if g is not None:
                    times["G"] = g
                for j, node in enumerate(cells):
                    base = make_cell(node, rng, True)
                    cell = Cell(base.Pp, list(base.z), b=1.1, q=.1001)
                    arrivals = sorted((times[link.src] + link.delay +
                                       (link.lag if high and link.src != "G" else 0.), p)
                                      for p, link in enumerate((node.x, node.y))
                                      if link.src in times)
                    for t, port in arrivals:
                        cell.deliver(port, t)
                    assert cell.quiesce() and len(cell.fires) <= 1
                    if cell.fires:
                        times[j] = cell.fires[0]
                out = times.get(outputs["out"].src)
                assert (out is not None) == (d is not None and g is None)
                if out is not None:
                    assert 0 <= out - depth <= .28
                count += 1
    print(f"PASS  {count} isolated veto cases at b=1.1 and q=0.1001")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    veto_edges()
    run(1, [(), ("a0",), ("b0",), ("E",), ("R",), ("F",), ("F",)], 0, False)
    run(2, [("a0", "b0"), ("a0",), ("b1",), ("a1",), ("a1",), ("b0",),
            ("E", "R"), ("E",), ("R",), ("F",), ("E",)], 147, True)
    run(1, [("R",), ("E",), ("a0",), ("b0",), ("E",), ("R",), ("F",)], 148, True)
