"""Generate one two-port receiver run on a trusted pinned kernel-R cell and PDK.

The extension changes final stimuli, clocks and recording. Optional runs add
a capacitive input load to one or both latches or the published noise sources.
Run each deck in a new interpreter. The device models are external inputs.
"""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import numpy as np
from spice_engine import transient

TU, PERIOD, T0 = 20e-6, 440e-6, 4.1e-6
FIRST = 22
# One original simultaneous reference follows the twenty single-port drives.
# The extension contains three order-reversed pairs of four-slot blocks.
PLAN = [(gap, who) for gap in (.36,.40,.44) for who in (1,2,2,1,2,1,1,2)]
NAMES = ["p", "x1.a", "x1.b", "x2.a", "x2.b", "x1.si", "x2.si",
         "vmem1","vmem2","x1.sen","x2.sen","vdd#branch","vpre#branch","vr0#branch"]


def verify(circuit, pdk):
    manifest = Path(__file__).with_name("spice-inputs.sha256")
    for line in manifest.read_text().splitlines():
        sig, path = line.split("  ",1)
        file = (pdk/path[4:]) if path.startswith("pdk/") else (circuit/path)
        if sha256(file.read_bytes()).hexdigest() != sig:
            raise ValueError("Pinned input mismatch "+path)


def model(pdk, seed):
    # Only the three transistor families instantiated by the two source files.
    lines = ["* Kernel R staggered receiver",f".param mc_mm_switch={int(bool(seed))} mc_pr_switch=0"]
    for typ in ("nfet_01v8","pfet_01v8","pfet_01v8_lvt"):
        root = pdk/"cells"/typ
        corner = "tt.pm3" if typ=="nfet_01v8" else "tt.corner"
        for name in (corner,"mismatch.corner"):
            path = root/("sky130_fd_pr__"+typ+"__"+name+".spice")
            lines.append(f'.include "{path}"')
    lines.append(f'.include "{pdk}/models/parameters/lod.spice"')
    lines.extend(s for s in (pdk/"models"/"all.spice").read_text().splitlines()
                 if not s.startswith(".include"))
    return lines


def clocks(port,plan):
    chan = {ch: [(0,int(ch=="r"))] for ch in "srbx"}
    ns = 1e-9
    for j,(gap,late) in enumerate(plan,FIRST):
        zero = j*PERIOD
        delay = gap*TU if port==late else 0
        start = zero+T0+delay
        chan["x"].extend([(zero+100*ns,chan["x"][-1][1]), (zero+101*ns,delay)])
        for ch,up,down in [("s",start,start+TU),("r",start-1e-6,zero+PERIOD-101*ns),
                           ("b",start,zero+PERIOD-101*ns)]:
            val = int(ch=="r")
            chan[ch].extend([(up,val),(up+ns,1-val),(down,1-val),(down+ns,val)])
    lines = []
    for ch,points in chan.items():
        assert all(y[0]>x[0] for x,y in zip(points,points[1:]))
        lines.append(f"vm{ch}{port} m{ch}{port} 0 pwl(")
        lines.extend(f"+ {x:.15g} {y:.15g}" for x,y in points)
        lines.append("+ )")
    return lines


def build(circuit,pdk,seed,plan,load_ff=0,noisy=False,exit_only=False):
    verify(circuit,pdk)
    lines = model(pdk,seed)
    data = (circuit/"cell.spice").read_text().splitlines()[1:-1]
    if noisy:
        z = json.loads((circuit/"noise.json").read_text())["params"]
        for node,white,pink in [("nzc","vncw","vncf"),("nzo","vnow","vnof"),
                                ("nzi","inmw",None),("nzm","vnmw","vnmf")]:
            original = f"v{node} {node} 0 dc 0"
            pos = data.index(original)
            flicker = z[pink] if pink else 0
            data[pos] += f" trnoise({z[white]:.6g} {z['tnz']:.6g} {int(bool(pink))} {flicker:.6g})"
    if load_ff:
        end = data.index(".ends")
        loads = ("b",) if exit_only else ("a","b")
        data[end:end] = [f"cprobe{key} {key} 0 {load_ff}f" for key in loads]
    if plan:
        lines.append(f".param paired_start={FIRST*PERIOD:.12g}")
        lines.extend(clocks(1,plan)+clocks(2,plan))
    for v in data:
        if v.startswith(".include blocks.spice"):
            v = f'.include "{circuit}/blocks.spice"'
        if plan:
            if v.startswith(".subckt rport "):
                v = v.replace(" ta=0 "," ms mr mb mx ta=0 ")
            if v.startswith(("x1 ","x2 ")):
                i = v[1]
                v = v.replace(" rport ",f" ms{i} mr{i} mb{i} mx{i} rport ")
            if v.startswith(("bip ","bsen ","brst ","bpreb ")):
                for name,ctrl in (("ksen","ms"),("krst","mr"),("kpreb","mb")):
                    v = v.replace("v("+name+")",f"(time >= {{paired_start}} ? v({ctrl}) : v({name}))")
                if v.startswith("bip "):
                    v = v.replace("- {t0})*{at}", "- {t0} - (time >= {paired_start} ? v(mx) : 0))*{at}")
                    assert "v(mx)" in v
        lines.append(v)
    lines += [".temp 27", ".save "+" ".join("i("+k.split("#")[0]+")" if "#" in k else "v("+k+")" for k in NAMES),
              ".end"]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("circuit",type=Path)
    parser.add_argument("pdk",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--seed",type=int,default=0)
    parser.add_argument("--reverse",action="store_true")
    parser.add_argument("--load",type=int,choices=(0,10),default=0)
    parser.add_argument("--exit-only", action="store_true",help="attach the capacitive load to b alone")
    parser.add_argument("--noise",action="store_true")
    parser.add_argument("--step",type=int,default=200,help="maximum step in ns")
    parser.add_argument("--periods",type=int,default=len(PLAN))
    args = parser.parse_args()
    if not (0<=args.periods<=len(PLAN) and 0<args.step<=200 and 0<=args.seed<=2147483647):
        raise ValueError("invalid run configuration")
    plan = PLAN[:args.periods]
    if args.reverse:
        plan = [(d,3-p) for d,p in plan]
    text = build(args.circuit.resolve(),args.pdk.resolve(),args.seed,plan,args.load,args.noise,args.exit_only)
    data, log = transient(text,(FIRST+len(plan))*PERIOD,args.step*1e-9,NAMES,args.seed)
    np.savez_compressed(args.output,**data,seed=args.seed,step=args.step,plan=np.array(plan),load=args.load,noisy=args.noise,exit_only=args.exit_only)
    print("Completed",args.output,"points",len(data["time"]))
    print("\n".join(x for x in log if "ngspice-" in x or "warning" in x.lower())[:1200])


if __name__=="__main__":
    main()
