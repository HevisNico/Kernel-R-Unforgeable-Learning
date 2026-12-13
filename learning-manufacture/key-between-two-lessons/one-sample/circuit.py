"""Load only FIRE with a pulse-width circuit and a strobed SR latch."""
from pathlib import Path
import argparse
import sys
import numpy as np
from plan import RUNS, schedule

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"physical-control"))
import bench
from cases import CASES

# The nominal early onset in the upstream circuit is 4.1 us into each 440 us
# period. The single evaluation pulse is at 11.7 to 11.9 us after that onset.
OUTPUT = """xiso p holdb vdd 0 inv
xbuf holdb holdp vdd 0 inv
rshort holdp lag 5.6meg
cshort lag 0 1p
xlag lag lagb vdd 0 inv
veval esrc 0 pulse(0 1.8 15.8u 1n 1n 199n 440u)
reval esrc eval 10k
ceval eval 0 20f
vrun rsrc 0 pulse(0 1.8 1u 1n 1n 437.999u 440u)
rrun rsrc run 10k
crun run 0 20f
xpick holdp lagb eval setb vdd 0 nand3
xkeep setb run held heldb vdd 0 srlatch
xbit heldb flag vdd 0 inv
cbit flag 0 10f
"""


def build(circuit, pdk, name):
    source, flip = RUNS[name]
    c = CASES[source]
    inputs = schedule(flip)
    # Change only the post-preparation plan. island.deck_for converts label 3
    # to two late pulses, including the case of a nonstandard gap.
    old = bench.island.plan_for
    bench.island.plan_for = lambda _: [(d/20., k) for d, k in inputs]
    try:
        deck, names, actual = bench.make(circuit, pdk, c.arm, c.seed, False, c.trim,
                                         gear=c.gear)
    finally:
        bench.island.plan_for = old
    assert actual == [(d/20., k) for d, k in inputs]
    # Append devices after the shunt, retaining the existing instance order.
    names += ["holdp", "lag", "lagb", "eval", "run", "setb", "flag"]
    deck = bench.swap(deck, ".save ", OUTPUT+".save v(holdp) v(lag) v(lagb) v(eval) "
                      "v(run) v(setb) v(flag) ")
    deck = bench.swap(deck, "bmaux otherloads 0 i = ",
                      "bmaux otherloads 0 i = max(0,-i(veval)) + max(0,-i(vrun)) + ")
    return deck, names, c, inputs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("circuit", type=Path)
    parser.add_argument("pdk", type=Path)
    parser.add_argument("name", choices=RUNS)
    parser.add_argument("out", type=Path)
    parser.add_argument("--dump", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use assertions")
    deck, names, cfg, inputs = build(args.circuit.resolve(), args.pdk.resolve(), args.name)
    if args.dump:
        args.out.write_text(deck)
        sys.exit()
    stop = (bench.paired.FIRST+len(inputs))*bench.paired.PERIOD
    data, log = bench.island.transient(deck, stop, cfg.step*1e-9, names, cfg.seed)
    for line in log:
        if any(s in line.lower() for s in ("warning", "ngspice-", "stepping succeeded")):
            print(line)
    assert all(np.isfinite(v).all() for v in data.values())
    print(args.name, cfg.arm, cfg.seed, "trials", len(inputs), "samples", len(data["time"]),
          "rail", data["local"].min(), data["local"].max())
    np.savez_compressed(args.out, **data, name=args.name, inputs=np.array(inputs),
                        seed=cfg.seed, arm=cfg.arm, step=cfg.step, trim=cfg.trim, gear=cfg.gear)
