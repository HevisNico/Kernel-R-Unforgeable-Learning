"""Audit the sampled receiver data and export one row per staggered pair."""
import csv
from collections import Counter
import sys
from pathlib import Path
import numpy as np
from paired import FIRST, PLAN, PERIOD, T0, TU, NAMES

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = {"nominal":(0,200,False,24), "mm2001":(2001,200,False,24),
         "rev2001":(2001,200,True,24), "mm6083":(6083,200,False,24),
         "rev6083":(6083,200,True,24), "fine2001":(2001,100,False,8), "mm2002":(2002,200,False,24),
         "load2002":(2002,200,False,24), "noise2002":(2002,200,False,24),
         "exit2002":(2002,200,False,24),"exitnoise2002":(2002,200,False,24),
         "exit2001":(2001,200,False,24),"exitrev2001":(2001,200,True,24),
         "exitnoise6083":(6083,200,True,24),
         "buf2002":(2002,200,False,24), "bufrev2002":(2002,200,True,24),
         "bufnoise2003":(2003,200,False,24)}


def cut(wave, slot):
    t = wave["time"]
    i,j = np.searchsorted(t,[slot*PERIOD,(slot+1)*PERIOD])
    sl = slice(max(0,i-1),min(len(t),j+1))
    w = {k:wave[k][sl] for k in NAMES}
    for key in ("late1", "late2"):
        if key in wave:
            w[key]=wave[key][sl]
    w["t"] = (t[sl]-slot*PERIOD-T0)/TU
    return w


def rises(w,name,level=.9):
    t, v = w["t"],w[name]
    ii = np.nonzero((v[:-1]<level) & (v[1:]>=level))[0]
    return t[ii]+(level-v[ii])*(t[ii+1]-t[ii])/(v[ii+1]-v[ii])


def segment(w,name,a,b):
    t, v = w["t"],w[name]
    assert t[0] <= a+1e-8 and t[-1] >= b-1e-8
    interior = (t>a) & (t<b)
    x = np.concatenate(([a],t[interior],[b]))
    y = np.concatenate(([np.interp(a,t,v)],v[interior],[np.interp(b,t,v)]))
    return x,y


def supply(w, name, voltage, a, b):
    x,y = segment(w,name,a,b)
    return -voltage*TU*1e9*np.trapezoid(y,x)


def single(w,p):
    a,b = (rises(w,f"x{p}.{k}") for k in ("a","b"))
    assert len(a)==len(b)==1 and 1 < a[0] < b[0]
    return a[0],b[0]


def run(path, case):
    seed, step, reverse, n = CASES[case]
    with np.load(path/(case+".npz"),allow_pickle=False) as archive:
        wave = {k:archive[k] for k in archive.files}
    assert int(wave.get("load",0)) == (10 if case.startswith(("load","noise","exit","buf")) else 0)
    assert bool(wave.get("noisy",False))==("noise" in case)
    assert bool(wave.get("exit_only",False))==case.startswith(("exit","buf"))
    assert bool(wave.get("buffered",False))==case.startswith("buf")
    assert int(wave["seed"])==seed and int(wave["step"])==step
    plan = [(d,3-p if reverse else p) for d,p in PLAN[:n]]
    assert np.array_equal(wave["plan"],plan)
    t = wave["time"]
    assert t[0] == 0 and np.all(np.diff(t)>0)
    assert abs(t[-1]-(FIRST+n)*PERIOD)<1e-12
    assert all(len(wave[k])==len(t) and np.isfinite(wave[k]).all() for k in NAMES)
    calibration = [single(cut(wave,slot),p) for slot,p in ((1,1),(11,2))]
    grid = [.02*int(np.floor(((a+b)/2+.4)/.02+.5)) for a,b in calibration]
    finalcal = [single(cut(wave,slot),p) for slot,p in ((10,1),(20,2))]
    fixed = [.02*int(np.floor(((a+b)/2+.4)/.02+.5)) for a,b in finalcal]
    base = cut(wave,21)
    f0 = rises(base,"p")
    assert len(f0)==1
    print(case,"calibration",*(f"{v:.5f}" for pair in calibration for v in pair),
          "grid",*(f"{v:.2f}" for v in grid),"joint FIRE",f"{f0[0]:.6f}")
    print("  Last single",*(f"{v:.5f}" for pair in finalcal for v in pair),
          "grid",*(f"{v:.2f}" for v in fixed))
    evidence = []
    bins = []
    for j,(gap,late) in enumerate(plan):
        w = cut(wave,j+FIRST)
        fire = rises(w,"p")
        row = dict(case=case, trial=j, gap=gap, late=late, fires=len(fire),
                   first_fire=fire[0] if len(fire) else -1)
        for p,s in enumerate(grid,1):
            a,b = single(w,p)
            launch = rises(w,f"x{p}.sen")
            assert len(launch)==1
            falls = rises(
                {"t":w["t"], "negative":-w[f"x{p}.sen"]},"negative",-.9)
            assert len(falls)==1 and falls[0]>launch[0]
            row[f"end{p}"] = falls[0]
            u,v = s-.025, s+.025
            high = segment(w,f"x{p}.a",u,v)[1]
            end = segment(w,f"x{p}.b",u,v)[1]
            # Require both latches to have the intended values throughout
            # the full sample aperture, using linear interpolation.
            volt = min(high.min()-.9,.9-end.max() if late==p else end.min()-.9)
            margin = min(u-a,b-v) if late==p else u-b
            alt = fixed[p-1]
            alt_hi = segment(w,f"x{p}.a",alt-.025,alt+.025)[1]
            alt_end = segment(w,f"x{p}.b",alt-.025,alt+.025)[1]
            alt_volt = min(alt_hi.min()-.9,.9-alt_end.max() if late==p else alt_end.min()-.9)
            alt_room = min(alt-.025-a,b-alt-.025) if late==p else alt-.025-b
            central = np.interp(s,w["t"],w[f"x{p}.a"])>.9 and np.interp(s,w["t"],w[f"x{p}.b"])<.9
            row.update({f"center_ok{p}":int(central==(late==p)),f"revised_sample{p}":alt,
                        f"revised_volts{p}":alt_volt,f"revised_room{p}":alt_room})
            row.update({f"sen{p}":launch[0], f"entry{p}":a,f"exit{p}":b,
                        f"sample{p}":s, f"room{p}":margin,f"volts{p}":volt,
                        f"writes{p}":len(rises(w,f"x{p}.si"))})
        row["skew_error"] = abs(abs(row["sen1"]-row["sen2"])-gap)
        row["revised_after"] = min(fixed)-.025-max(row["end1"],row["end2"])
        row["after_pulses"] = min(grid)-.025-max(row["end1"],row["end2"])
        for rail,voltage in (("vdd",1.8),("vpre",1.3),("vr0",1.25)):
            row[rail+"_nJ"] = supply(w,rail+"#branch",voltage,-T0/TU,(PERIOD-T0)/TU)
        # 0.02-unit bin means of the VDD current from t=0 through t=6.
        times = np.arange(301)*.02
        trace = [-supply(w,"vdd#branch",-1.,a,b)/(1000*(b-a)*TU)
                 for a,b in zip(times,times[1:])]
        bins.append(trace)
        evidence.append(row)
    ok = [r for r in evidence if r["fires"]==1 and r["after_pulses"]>0
          and min(r["volts1"],r["volts2"])>0 and not (r["writes1"] or r["writes2"])]
    print("  Slots",len(evidence),"pass",len(ok),"minimum time room",
          f"{min(min(r['room1'],r['room2']) for r in evidence):.6f}",
          "minimum V margin",f"{min(min(r['volts1'],r['volts2']) for r in evidence):.5f}")
    revised = [r for r in evidence if r["fires"]==1 and r["revised_after"]>0
               and min(r["revised_volts1"],r["revised_volts2"])>0
               and not (r["writes1"] or r["writes2"])]
    central = sum(r["center_ok1"]*r["center_ok2"] for r in evidence)
    print("  First grid centre only",central,"last single full aperture",len(revised),
          "minimum time room",f"{min(min(r['revised_room1'],r['revised_room2']) for r in evidence):.6f}",
          "minimum V margin",f"{min(min(r['revised_volts1'],r['revised_volts2']) for r in evidence):.5f}")
    return evidence,np.array(bins)


def main(path, out):
    cases = {}
    for case in CASES:
        if (path/(case+".npz")).is_file():
            cases[case] = run(path,case)
    data = [r for rows,bins in cases.values() for r in rows]
    if not data:
        raise RuntimeError("No matching traces")
    out.mkdir(exist_ok=True,parents=True)
    with (out/"paired-results.csv").open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=data[0].keys(),lineterminator="\n")
        writer.writeheader()
        for row in data:
            writer.writerow({k:f"{v:.10g}" if isinstance(v,float) else v for k,v in row.items()})
    print("Slots",len(data),"FIRE counts",dict(Counter(r["fires"] for r in data)),
          "write-enable rises",sum(r["writes1"]+r["writes2"] for r in data))
    print("Largest absolute onset-gap error",f"{max(r['skew_error'] for r in data):.7f}",
          "minimum post-pulse gap",f"{min(r['after_pulses'] for r in data):.6f}")
    print("Minimum post-pulse gap after revision",f"{min(r['revised_after'] for r in data):.6f}")
    for k,(rows,_) in cases.items():
        power = [sum(r["vdd_nJ"] for r in rows[i:i+4]) for i in range(0,len(rows),4)]
        codes = [round(64*x) for x in power]
        assert all(0 <= v < 65536 for v in codes)
        same = sum(x==y for x,y in zip(codes[::2],codes[1::2]))
        print(k,"neighbouring opposite blocks with equal 16-bit VDD totals",same,"of",len(codes)//2)
    for c,d in (("mm2001","rev2001"),("mm6083","rev6083"),("mm2001","fine2001"),("mm2002","load2002"),
                ("exit2001","exitrev2001"),("buf2002","bufrev2002")):
        if c not in cases or d not in cases:
            continue
        x,xx = cases[c]
        y,yy = cases[d]
        if "rev" in d:
            with np.load(path/(c+".npz")) as w1, np.load(path/(d+".npz")) as w2:
                mask1=w1["time"]<FIRST*PERIOD
                mask2=w2["time"]<FIRST*PERIOD
                names=["time"]+NAMES+(["late1","late2"] if c.startswith("buf") else [])
                equal=all(np.array_equal(w1[k][mask1],w2[k][mask2]) for k in names)
            print(c,d,"identical stored pre-extension samples",equal)
        f = [abs(a["first_fire"]-b["first_fire"]) for a,b in zip(x,y)]
        q = [abs(a["vdd_nJ"]-b["vdd_nJ"]) for a,b in zip(x,y)]
        delta = np.max(abs(xx[:len(y)]-yy),axis=1)
        bx,by=[[sum(r["vdd_nJ"] for r in data[i:i+4]) for i in range(0,len(y),4)]
               for data in (x,y)]
        equals=sum(round(64*a)==round(64*b) for a,b in zip(bx,by))
        print(c,d,"max 4-period VDD energy shift (pJ)",f"{1000*max(abs(a-b) for a,b in zip(bx,by)):.5f}",
              "same 16-bit code",equals,"of",len(bx))
        print(c,d,"max FIRE shift",f"{max(f):.7f}","max VDD energy shift (pJ)",f"{max(q)*1000:.5f}",
              "range of peaks in bin differences (uA)", f"{min(delta):.5f}",f"{max(delta):.5f}")
    with (out/"vdd-bins.csv").open("w",newline="") as file:
        writer=csv.writer(file,lineterminator="\n")
        writer.writerow(["case","trial"]+[f"bin{i:03d}_uA" for i in range(300)])
        for k,(_,bins) in cases.items():
            for j,row in enumerate(bins):
                writer.writerow([k,j]+[f"{v:.9f}" for v in row])
    if len(cases)!=len(CASES):
        raise SystemExit("Partial evidence only")


if __name__=="__main__":
    if len(sys.argv)!=3:
        raise SystemExit("Pass input trace directory and output directory")
    main(Path(sys.argv[1]), Path(sys.argv[2]))
