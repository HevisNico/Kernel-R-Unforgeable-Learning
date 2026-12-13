"""A short transistor test of one-way capture with twenty Kernel R SR latches.

The stimulus substitutes for the comparator bank. The counter, comparator
front end, buffers, clock generator and serial interface are outside this run.
"""
from pathlib import Path
import numpy as np
import sys
import island


def stimuli(j):
    # For the two ranges, visit all levels, reset the comparator input between
    # visits, then toggle it together across the entire bank. These are logic
    # demands, not amplified current measurements.
    if j<13:
        return [v for k in range(1,14) for v in (int(j<k),0)]+[1,0]*5
    return [v for k in range(1,8) for v in (int(j-13<k),0)]+[1,0]*11


def drive(key,values):
    # A quiet 100 ns aperture at the end of each cycle.
    points=[(0,values[0])]
    for k,v in enumerate(values[1:],1):
        if v!=values[k-1]:
            points.extend([(k*400,values[k-1]),(k*400+1,v)])
    return [f"v{key} {key} 0 pwl("]+[f"+ {t}n {1.8*v:.1f}" for t,v in points]+["+ )"]


def run(base,circuit,pdk,seed):
    island.prepare(base.resolve())
    pdk=pdk.resolve()
    circuit=circuit.resolve()
    island.paired.verify(circuit,pdk)
    lines=island.paired.model(pdk,seed)
    lines+=[f'.include "{circuit}/blocks.spice"',".option scale=1e-6",
            ".option reltol=1e-4 abstol=1e-13 vntol=1e-7 chgtol=1e-17 gmin=1e-16",
            "vlogic vlogic 0 1.8"]
    names=[]
    for j in range(20):
        s,r="s"+str(j),"r"+str(j)
        req=stimuli(j)
        assert len(req)==36
        active=[1,1]+[1-v for v in req]
        inhibit=[0]+[1]*37
        lines+=drive(s,active if j<13 else inhibit)
        lines+=drive(r,inhibit if j<13 else active)
        lines+=[f"xbit{j} {s} {r} q{j} bar{j} vlogic 0 srlatch",f"cbit{j} q{j} 0 10f"]
        names.append(f"q{j}")
    lines+=[".temp 27",".save "+" ".join(f"v({k})" for k in names),".end"]
    wave,log=island.transient("\n".join(lines),38*400e-9,10e-9,names,seed)
    t=wave["time"]
    volt=10.
    success=transitions=0
    for j in range(20):
        y=wave[f"q{j}"]
        live=y[t>=500e-9]>.9
        transitions+=np.count_nonzero(live[1:]!=live[:-1])
        set_once=False
        for k,demand in enumerate(stimuli(j)):
            set_once|=bool(demand)
            target=set_once if j<13 else not set_once
            lo=(k+2)*400e-9+275e-9
            hi=lo+100e-9
            v=np.r_[np.interp(lo,t,y),y[(t>lo)&(t<hi)],np.interp(hi,t,y)]
            margin=min(v)-.9 if target else .9-max(v)
            volt=min(margin,volt)
            success+=int(margin>0)
    print("Seed",seed,"latch apertures",int(success),"/ 720","transitions",int(transitions),
          "min voltage margin",f"{volt:.5f}")
    for s in log:
        if "warning" in s.lower() or "ngspice-" in s.lower():
            print(s)
    assert success==720 and transitions==20


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=5:
        raise SystemExit("Pass staggered-contact, circuit, pdk and mismatch seed")
    run(*map(Path,sys.argv[1:4]),int(sys.argv[4]))
