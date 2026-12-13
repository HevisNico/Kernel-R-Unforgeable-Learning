"""Power the buffered receiver from a ballast, a capacitor and a local SKY130 shunt."""
from pathlib import Path
from hashlib import sha256
import sys
import argparse
import numpy as np

def prepare(base):
    global paired, buffered, transient
    for line in Path(__file__).with_name("reference.sha256").read_text().splitlines():
        digest, rel = line.split("  ",1)
        if sha256((base / rel).read_bytes()).hexdigest()!=digest:
            raise RuntimeError("Reference mismatch: "+rel)
    sys.path.insert(0,str(base))
    import paired, buffered
    from spice_engine import transient


def feeder(trim, cap, esr, bus):
    # The reference and load drivers are local macromodels. The error amplifier,
    # sink and readout inverters are the transistors of the pinned SKY130 deck.
    return f"""
vbus bus ret {bus:.9g}
vret ret 0 0
rfeed bus local 3000
resr local tank {esr:.12g}
ctank tank 0 {cap:.12g}u
rhi local fb 140k
rlo fb 0 40k
vtrim trim 0 {trim:.12g}
ireg ireg 0 10u
xreg fb trim ctl ireg local 0 opamp
vsink local sink 0
xsh sink ctl 0 0 sky130_fd_pr__nfet_01v8 w=40 l=0.5
iaux local 0 50u
vdd local vdd 0
"""


def plan_for(reverse):
    original=[(gap,3-p if reverse else p) for gap,p in paired.PLAN]
    # The two runs then drive the same two public rejection blocks.
    return original+[(.40,p) for p in (0,3,3,0,3,0,0,3)]


def deck_for(circuit,pdk,seed,reverse,noisy,trim,cap,esr,bus):
    plan=plan_for(reverse)
    original=paired.clocks
    def clocks(port,plan):
        # 0 denotes both early, 3 both late.
        return original(port,[(gap,port if p==3 else p) for gap,p in plan])
    paired.clocks=clocks
    try:
        text,names=buffered.buffer_deck(circuit,pdk,seed,plan,noisy)
    finally:
        paired.clocks=original
    assert text.count("vdd vdd 0 {vddv}")==1
    text=text.replace("vdd vdd 0 {vddv}","* the metered feed is below")
    # Positive output current is charged one for one to the local supply.
    # No credit for current sunk at a reference or driver.
    refs=("vr0","vfire","vreopen","vcm","vhi","vlo","vpre","vinit")
    for a in refs:
        assert "\n"+a+" " in text
    main=[f"max(0,-i({a}))" for a in refs]
    # Inside a port, place a series ammeter on each behavioural drive.
    drivers=("bsen","brst","bpreb","bvcmn","bdrv","bvrs","vrsti")
    per_port=[]
    new=[]
    seen=set()
    for line in text.splitlines():
        key=line.partition(" ")[0]
        if key in drivers+("bvrm",):
            cols=line.split()
            node=cols[1]
            assert cols[2]=="0" and key not in seen
            seen.add(key)
            cols[1]="drive"+key
            new.append(" ".join(cols))
            new.append(f"vm{key} drive{key} {node} 0")
            (main if key=="bvrm" else per_port).append(f"max(0,i(vm{key}))")
        elif line==".ends":
            new.append("vloads vdd portloads 0")
            new.append("bloads portloads 0 i = "+" + ".join(per_port))
            new.append(line)
        elif line==".end":
            continue
        else:
            new.append(line)
    assert seen==set(drivers+("bvrm",))
    new.extend(["vmaux vdd otherloads 0","bmaux otherloads 0 i = "+" + ".join(main)])
    new.extend(feeder(trim,cap,esr,bus).strip().splitlines())
    v=["local","tank","ctl"]
    sources=["vbus","vret","vsink","vmaux","v.x1.vloads","v.x2.vloads"]
    new.append(".save "+" ".join([f"v({k})" for k in v]+[f"i({k})" for k in sources]))
    new.append(".end")
    return "\n".join(new),names+v+[s+"#branch" for s in sources],plan


def run(a):
    prepare(a.base.resolve())
    deck,names,plan=deck_for(a.circuit.resolve(),a.pdk.resolve(),a.seed,a.reverse,
                             a.noise,a.trim,a.cap,a.esr,a.bus)
    if a.gear:
        deck=deck.replace(".temp 27",".temp 27\n.option method=gear maxord=2")
    if a.prefix:
        if not 1<=a.prefix<=len(plan):
            raise ValueError("Invalid trial count")
        plan=plan[:a.prefix]
    stop=(paired.FIRST+len(plan))*paired.PERIOD if not a.calibrate else 250e-6
    data,log=transient(deck,stop,a.step*1e-9,names,a.seed)
    print("Initialization",*[s for s in log if "stepping" in s.lower() and
          ("starting" in s.lower() or "succeeded" in s.lower() or "failed" in s.lower() or "completed" in s.lower())])
    for p in (1,2):
        data[f"x{p}.b"]=data.pop(f"exit{p}")
    for k in data:
        if not np.all(np.isfinite(data[k])):
            raise RuntimeError("Invalid trace "+k)
    print("Solver",*[s for s in log if "ngspice-" in s or "warning" in s.lower()][:6])
    print("Samples",len(data["time"]),"local V",*(f"{v:.9f}" for v in
          (data["local"].min(),data["local"].max(),data["local"][-1])))
    if a.calibrate:
        # Estimate the offset before the first active period. No secret input.
        t=data["time"]
        mask=t>=210e-6
        avg=np.trapezoid(data["local"][mask],t[mask])/np.ptp(t[mask])
        revised=round((a.trim+(1.8-avg)/4.5)*100000)/100000
        print("Idle mean",f"{avg:.10f}","trim",f"{revised:.5f}")
        return
    if not a.output:
        raise ValueError("An output file is required")
    np.savez_compressed(a.output,**data,seed=a.seed,step=a.step,plan=np.array(plan),
                        cap=a.cap,esr=a.esr,trim=a.trim,bus=a.bus,
                        load=10,noisy=a.noise,exit_only=True,buffered=True,gear=a.gear)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p=argparse.ArgumentParser()
    for name in ("base","circuit","pdk"):
        p.add_argument(name,type=Path)
    p.add_argument("--output",type=Path)
    p.add_argument("--seed",type=int,required=True)
    p.add_argument("--calibrate",action="store_true")
    p.add_argument("--reverse",action="store_true")
    p.add_argument("--noise",action="store_true")
    p.add_argument("--trim",type=float,default=.4)
    p.add_argument("--cap",type=float,default=10.)
    p.add_argument("--esr",type=float,default=.02)
    p.add_argument("--bus",type=float,default=3.3)
    p.add_argument("--gear",action="store_true")
    p.add_argument("--prefix",type=int,default=0)
    p.add_argument("--step",type=int,default=200)
    run(p.parse_args())
