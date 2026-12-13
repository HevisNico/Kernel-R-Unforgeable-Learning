"""Read the coupled transients and compare all 0.4 us bins, including resets."""
from pathlib import Path
import csv
import sys
import numpy as np
from island import prepare, plan_for

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES={"regulated2002":(2002,False,False,.39976,3.3),
       "reverse2002":(2002,True,False,.39976,3.3),
       "noisy2003":(2003,False,True,.39402,3.3),
       "low2002":(2002,False,False,.39976,3.1745),
       "gear2002":(2002,False,False,.39976,3.3),
       "gearreverse2002":(2002,True,False,.39976,3.3)}
UNITS=("external","local_load","shunt","reference","control")


def mean_bins(t,v,edges):
    """Integrate the piecewise-linear interpolant, including both bin edges."""
    assert t[0]<=edges[0] and t[-1]+1e-14>=edges[-1]
    area=np.concatenate(([0.],np.cumsum(np.diff(t)*(v[:-1]+v[1:])*.5)))
    pos=np.clip(np.searchsorted(t,edges,side="right")-1,0,len(t)-1)
    final=area[pos]+(edges-t[pos])*(v[pos]+np.interp(edges,t,v))*.5
    return np.diff(final)/np.diff(edges)


def falls(w,node):
    return rises({"t":w["t"], "negative":-w[node]},"negative",-.9)


def trial(w,idx,case,late,gap,clocks):
    fires=rises(w,"p")
    si=sum(len(rises(w,f"x{p}.si")) for p in (1,2))
    peak=max(max(w[f"x{p}.si"]) for p in (1,2))
    row=dict(case=case,trial=idx,late=late,gap=gap,fires=len(fires),
             fire=fires[0] if len(fires) else -1,si_rises=si,peak_si_V=peak)
    last=-1
    correct=True
    for p,s in enumerate(clocks,1):
        up=rises(w,f"x{p}.sen")
        down=falls(w,f"x{p}.sen")
        hit=falls(w,f"late{p}")
        expected=int(late in (3,p))
        y=segment(w,f"late{p}",s-.025,s+.025)[1]
        margin=min(y)-.9 if expected else .9-max(y)
        valid=(len(hit)==len(up)==len(down)==1)
        if valid:
            valid=abs(up[0]-gap*expected)<.001 and abs(down[0]-up[0]-1)<.001
        if not valid:
            correct=False
        if len(down):
            last=max(last,down[-1])
        edge=hit[0] if len(hit)==1 else -1.
        slack=edge-s-.025 if expected else s-.025-edge
        row.update({f"clock{p}":s,f"transition{p}":edge,f"slack{p}":slack,
                    f"margin{p}_V":margin,f"expected{p}":expected})
        correct &= bool(margin>0 and slack>0)
    row["after"]=min(clocks)-.025-last
    row["ok"]=int(correct and row["after"]>0 and len(fires)==1 and not si)
    return row


def inspect(case,root):
    seed,rev,noise,trim,bus=CASES[case]
    path=root/(case+".npz")
    with np.load(path,allow_pickle=False) as f:
        d={k:f[k] for k in f.files}
    assert int(d["seed"])==seed and bool(d["noisy"])==noise and d["trim"]==trim
    gear=case.startswith("gear")
    assert d["cap"]==10 and d["esr"]==.02 and d["bus"]==bus
    assert bool(d.get("gear",False))==gear and d["step"]==(100 if gear else 200)
    assert d["load"]==10 and d["exit_only"] and d["buffered"]
    plan=plan_for(rev)[:(4 if gear else 32)]
    assert np.array_equal(d["plan"],plan)
    t=d["time"]
    start=FIRST*PERIOD
    assert t[0]==0 and np.all(np.diff(t)>0)
    assert abs(t[-1]-(FIRST+len(plan))*PERIOD)<1e-12
    assert all(np.isfinite(v).all() for v in d.values())
    ext=-d["vbus#branch"]*1e6
    loc=d["vdd#branch"]*1e6
    back=-d["vret#branch"]*1e6
    sink=d["vsink#branch"]*1e6
    refs=d["vmaux#branch"]*1e6
    ctrl=(d["v.x1.vloads#branch"]+d["v.x2.vloads#branch"])*1e6
    err=max(abs(back-ext))
    law=max(abs((bus-d["local"])*1e6/3000-ext))
    assert err<1e-5 and law<1e-5
    clocks=[]
    for p,k in ((1,10),(2,20)):
        v=falls(cut(d,k),f"late{p}")
        assert len(v)==1
        clocks.append(round((v[0]+.18)*50)/50)
    rows=[trial(cut(d,FIRST+j),j,case,late,gap,clocks)
          for j,(gap,late) in enumerate(plan)]
    edges=np.linspace(start,(FIRST+len(plan))*PERIOD,len(plan)*1100+1)
    arr={k:mean_bins(t,v,edges).reshape((len(plan),1100))
         for k,v in zip(UNITS,(ext,loc,sink,refs,ctrl))}
    for j,row in enumerate(rows):
        for k,values in arr.items():
            row[k+"_uA"]=values[j].mean()
        row["external_min_uA"]=arr["external"][j].min()
        row["external_max_uA"]=arr["external"][j].max()
    def envelope(x):
        return " ".join(f"{z:.8f}" for z in (min(x),max(x)))
    print(case,"points",len(t),"Vtrim",trim,"full local V range",envelope(d["local"]))
    print("  All external uA",envelope(ext),"max branch law and return residual (uA)",f"{max(law,err):.3g}")
    print("  Clocks",*clocks,"split passes",sum(r["ok"] for r in rows[:24]),"/",len(rows[:24]),
          "equal-input passes",sum(r["ok"] for r in rows[24:]),"/",len(rows[24:]))
    print("  FIRE count",sum(r["fires"] for r in rows),"SI rises",sum(r["si_rises"] for r in rows),
          "peak SI (V)",f"{max(r['peak_si_V'] for r in rows):.6f}")
    print("  Min timing, after enables, voltage",*(f"{x:.7f}" for x in
          (min(min(r["slack1"],r["slack2"]) for r in rows),min(r["after"] for r in rows),
           min(min(r["margin1_V"],r["margin2_V"]) for r in rows))))
    print("  All extended bin means (uA)",*(f"{k}={a.mean():.7f}" for k,a in arr.items()))
    print("  Charge per active period from bus (nC)",f"{arr['external'].mean()*PERIOD*1e3:.7f}",
          "energy (nJ)",f"{arr['external'].mean()*PERIOD*1e3*bus:.7f}")
    for k in ("local_load","external"):
        print("  Extended bin range (uA)",k,envelope(arr[k].ravel()))
    for q in (.5,.1):
        values,counts=np.unique(np.rint(arr["external"]/q).astype(int),return_counts=True)
        print("  External codes",q,"uA",list(zip(values.tolist(),counts.tolist()))[:10])
    print("  Input energy / metered local load energy",
          f"{bus*arr['external'].mean()/mean_bins(t,d['local']*loc,edges).mean():.6f}")
    return rows,arr


def dump(path,rows):
    with path.open("w",newline="") as file:
        w=csv.DictWriter(file,fieldnames=rows[0].keys(),lineterminator="\n")
        w.writeheader()
        for row in rows:
            w.writerow({k:f"{v:.12g}" if isinstance(v,float) else v for k,v in row.items()})


def compare(u,v,root):
    a,x=u
    b,y=v
    with np.load(root/(a[0]["case"]+".npz")) as l,np.load(root/(b[0]["case"]+".npz")) as r:
        m=l["time"]<FIRST*PERIOD
        n=r["time"]<FIRST*PERIOD
        same=all(np.array_equal(l[k][m],r[k][n]) for k in l.files if l[k].shape==m.shape)
    print("Matched quiet runs, identical saved preparation",same)
    out=[]
    for j,(p,q) in enumerate(zip(a,b)):
        assert (p["late"]+q["late"]==3) if j<24 else p["late"]==q["late"]
        row=dict(trial=j,split=int(j<24),FIRE_ns=abs(p["fire"]-q["fire"])*TU*1e9)
        for k in UNITS:
            row[k+"_peak_uA"]=max(abs(x[k][j]-y[k][j]))
        for step in (1,.5,.1,.01,.001,.0001):
            row[f"unequal_{step}_uA"]=int(np.count_nonzero(
                np.rint(x["external"][j]/step)!=np.rint(y["external"][j]/step)))
        out.append(row)
    for name,rows in [("Opposite arrivals",out[:24]),("Identical tail inputs",out[24:])]:
        if not rows:
            continue
        print(name,len(rows),"trials x 1100 bins")
        for k in UNITS:
            key=k+"_peak_uA"
            print("  Peak difference (uA)",k,*(f"{z:.10f}" for z in
                  (rows[0][key],max(row[key] for row in rows))))
        print("  Peak FIRE shift (ns)",f"{max(r['FIRE_ns'] for r in rows):.6f}")
        print("  Unequal codes",*(k+"="+str(sum(r[k] for r in rows))
              for k in rows[0] if k.startswith("unequal")))
    return out


def main(base,root,out):
    global cut, rises, segment, TU, FIRST, PERIOD
    prepare(base)
    from read_traces import cut,rises,segment,TU,FIRST,PERIOD
    results={k:inspect(k,root) for k in CASES if (root/(k+".npz")).exists()}
    out.mkdir(exist_ok=True,parents=True)
    if results:
        dump(out/"periods.csv",[r for rows,_ in results.values() for r in rows])
    contrasts=[]
    for c,d in (("regulated2002","reverse2002"),("gear2002","gearreverse2002")):
        if c in results and d in results:
            print("Compare",c,d)
            contrasts.extend([dict(case=c,**v) for v in compare(results[c],results[d],root)])
    if contrasts:
        dump(out/"matched.csv",contrasts)
    if {"regulated2002","reverse2002","gear2002","gearreverse2002"}<=results.keys():
        p,q,r,s=[results[z][1]["external"][:4] for z in
                 ("regulated2002","reverse2002","gear2002","gearreverse2002")]
        print("Four matched trials, solver comparison in nA")
        for a,b in ((p,q),(r,s)):
            print("  Reversal, maximum absolute increment",f"{np.max(abs(a-b))*1000:.7f}")
        print("  Same schedule maximum shifts",*(f"{np.max(abs(x-y))*1000:.7f}" for x,y in ((p,r),(q,s))))
        print("  Difference of the two reversal contrasts",f"{np.max(abs((p-q)-(r-s)))*1000:.7f}")
    if len(results)!=len(CASES):
        raise SystemExit("Partial evidence only")


if __name__=="__main__":
    if len(sys.argv)!=4:
        raise SystemExit("Pass staggered-contact, waveform directory and output directory")
    main(*map(Path,sys.argv[1:]))
