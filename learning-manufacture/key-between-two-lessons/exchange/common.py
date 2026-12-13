"""Passive summing input and a SKY130 window detector. All inputs are public tests."""
from pathlib import Path
import argparse
import sys
import numpy as np
from inputs import stimulus

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"staggered-contact"))
import paired
from spice_engine import transient

PERIOD = 50


def drive(port, plan):
    # Voltage in hundredths of a volt, gap in tenths of a microsecond.
    lines = [f"v{port} in{port} 0 pwl(0 0"]
    for j, (label, gap, left, right) in enumerate(plan):
        start = 1000*PERIOD*j+4100+int(bool(label & port))*gap*100
        level = (left if port == 1 else right)/100
        lines.append(f"+ {start}n 0 {start+10}n {level} {start+20000}n {level} {start+20010}n 0")
    return lines+["+ )"]


FRONT = """
.temp 27
.option scale=1e-6 reltol=1e-4 abstol=1e-13 vntol=1e-7 chgtol=1e-17
vdd vdd 0 1.8
vlow lower 0 .30
vhigh upper 0 .90
r1 in1 joint 10k
r2 in2 joint 10k
cj joint 0 10p
iblo iblo 0 10u
ibhi ibhi 0 10u
xlo joint lower above iblo vdd 0 comp
xhi upper joint below ibhi vdd 0 comp
vclock src 0 pulse(0 1.8 9.1u 1n 1n 199n 50u)
rclock src tick 10k
cclock tick 0 20f
vrun src2 0 pulse(0 1.8 1u 1n 1n 45.999u 50u)
rrun src2 run 10k
crun run 0 20f
xpick above below tick sb vdd 0 nand3
xkeep sb run held heldb vdd 0 srlatch
xbit heldb flag vdd 0 inv
cbit flag 0 10f
.save v(joint) v(above) v(below) v(flag) v(tick) v(run) v(in1) v(in2) i(vdd)
.end"""


def simulate(cell, pdk, mode, seed, file):
    paired.verify(cell, pdk)
    plan = stimulus(mode)
    lines = paired.model(pdk, seed)+[f'.include "{cell}/blocks.spice"']
    front = FRONT
    if mode == "skew":
        front = front.replace("r1 in1 joint 10k", "r1 in1 joint 10.2k")
    lines += drive(1, plan)+drive(2, plan)+front.strip().splitlines()
    names = ["joint", "above", "below", "flag", "tick", "run", "in1", "in2", "vdd#branch"]
    stop = len(plan)*PERIOD*1e-6
    data, log = transient("\n".join(lines), stop, 500e-9, names, seed)
    print(mode, seed, len(plan), len(data["time"]), flush=True)
    for line in log:
        if any(s in line.lower() for s in ("warning", "ngspice-", "stepping succeeded")):
            print(line)
    assert all(np.isfinite(v).all() for v in data.values())
    np.savez(file, **data, inputs=plan, seed=seed, mode=mode)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("cell", type=Path)
    p.add_argument("pdk", type=Path)
    p.add_argument("mode", choices=("session", "endpoints", "skew"))
    p.add_argument("seed", type=int)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    if not __debug__:
        p.error("Use assertions")
    simulate(args.cell.resolve(), args.pdk.resolve(), args.mode, args.seed, args.out)
