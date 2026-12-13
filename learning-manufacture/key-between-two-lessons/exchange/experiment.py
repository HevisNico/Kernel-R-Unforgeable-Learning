"""Matched two-port exchange tests on synthetic, public command schedules."""
from pathlib import Path
import argparse
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"one-sample"))
import circuit
from plan import schedule
from cases import CASES

from design import SITES, SOURCES


def inputs(mask):
    assert 0 <= mask <= 9
    if mask == 9:  # Redundant breakpoint, baseline commands.
        mask = 0
    plan = schedule(False)
    for i, site in enumerate(SITES):
        gap, label = plan[site]
        assert label in (1, 2)
        if mask >> i & 1:
            plan[site] = (gap, 3-label)
    return plan


def make(models, pdk, arm, mask):
    source = SOURCES[arm]
    cfg = CASES[source]
    if arm == "learnG":
        cfg = cfg._replace(gear=True, step=100)
    previous = circuit.schedule
    circuit.schedule = lambda _: inputs(mask)
    circuit.RUNS["exchange"] = (source, False)
    old = CASES[source]
    CASES[source] = cfg
    try:
        deck, names, _, plan = circuit.build(models, pdk, "exchange")
    finally:
        CASES[source] = old
        circuit.schedule = previous
        del circuit.RUNS["exchange"]
    if mask == 9:
        # Split a constant piece of the first delay drive in two. No pulse changes.
        a = "+ 0.010560101 7.2e-06\n+ 0.0110001 7.2e-06"
        b = a.replace("\n", "\n+ 0.0105612345 7.2e-06\n")
        start, tail = deck.split("vmx1 mx1 0 pwl(")
        drive, rest = tail.split("+ )", 1)
        deck = start+"vmx1 mx1 0 pwl("+circuit.bench.swap(drive, a, b)+"+ )"+rest
    if arm == "preset":
        deck = circuit.bench.swap(deck, "vinit=0.3895", "vinit=0.3841")
    return deck, names, cfg, plan


def simulate(models, pdk, arm, mask, path):
    deck, names, cfg, plan = make(models, pdk, arm, mask)
    bench = circuit.bench
    stop = (bench.paired.FIRST+len(plan))*bench.paired.PERIOD
    data, log = bench.island.transient(deck, stop, cfg.step*1e-9, names, cfg.seed)
    for line in log:
        if any(s in line.lower() for s in ("warning", "ngspice-", "stepping succeeded")):
            print(line)
    assert all(np.isfinite(v).all() for v in data.values())
    print(arm, mask, cfg, "samples", len(data["time"]), "rail",
          data["local"].min(), data["local"].max())
    np.savez_compressed(path, **data, name=arm, inputs=np.array(plan), seed=cfg.seed,
                        arm=cfg.arm, step=cfg.step, trim=cfg.trim, gear=cfg.gear)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("models", type=Path)
    parser.add_argument("pdk", type=Path)
    parser.add_argument("arm", choices=SOURCES)
    parser.add_argument("mask", type=int, choices=range(10))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use assertions")
    simulate(args.models.resolve(), args.pdk.resolve(), args.arm, args.mask, args.out)
