"""Audit an exit-only observation and any write pulse over the full period."""
from pathlib import Path
import csv
import sys
import numpy as np
from read_traces import CASES, cut, segment, rises, FIRST, TU, T0, PERIOD

if not __debug__:
    raise RuntimeError("Enable assertions")


def test_case(path,case):
    with np.load(path/(case+".npz"),allow_pickle=False) as archive:
        data={k:archive[k] for k in archive.files}
    assert bool(data.get('exit_only',False)) == case.startswith(('exit','buf'))
    buffered=bool(data.get('buffered',False))
    assert buffered==case.startswith('buf')
    def transition(w,p):
        if buffered:
            # Calibrate and read entirely downstream of the inverter.
            signal=w[f"late{p}"]
            edges=rises({"t":w["t"], "v":-signal},"v",-.9)
        else:
            edges=rises(w,f"x{p}.b")
        assert len(edges)==1
        return edges[0]
    n=CASES[case][-1]
    assert len(data["plan"])==n
    trained = [transition(cut(data,k),p) for p,k in ((1,10),(2,20))]
    grid = [.02*int(np.floor((b+.18)/.02+.5)) for b in trained]
    events=[]
    ok=joint=fixed=0
    for j,(gap,late) in enumerate(data["plan"],FIRST):
        w=cut(data,j)
        one_fire=len(rises(w,"p"))==1
        passed=[one_fire]
        clear=True
        for p,(b,s) in enumerate(zip(trained,grid),1):
            # For this decoder only the exit signal is sampled.
            u=w[f"x{p}.si"]
            start,stop=s-.025,s+.025
            y=segment(w,f"late{p}" if buffered else f"x{p}.b",start,stop)[1]
            expect_high=(p==late) if buffered else (p!=late)
            margin=y.min()-.9 if expect_high else .9-y.max()
            crossed=transition(w,p)
            elapsed=crossed-(gap if p==late else 0)
            room=crossed-stop if late==p else start-crossed
            before=[]
            for q in (1,2):
                down=rises({"t":w["t"], "v":-w[f"x{q}.sen"]},"v",-.9)
                assert len(down)==1
                before.append(down[0])
            after=start-max(before)
            # Pairs must meet the voltage test at every saved sample and
            # interpolated aperture edge. Count resets as part of the trial.
            read=bool(margin>0 and room>0 and after>0)
            passed.append(read)
            rise=rises(w,f"x{p}.si")
            fall=rises({"t":w["t"],"v":-u},"v",-.9)
            assert len(rise)==len(fall) and np.all(fall>=rise)
            clear &= not len(rise)
            when=(PERIOD-T0-TU*rise[0])*1e9 if len(rise) else 0.
            width=TU*1e12*np.sum(fall-rise)
            events.append(dict(case=case,trial=j-FIRST,port=p,late=int(late==p),
                               trained_exit=b,clock=s,exit=crossed,slip=elapsed-b,
                               after=after,room=room,volts=margin,read=int(read),
                               one_fire=int(one_fire),writes=len(rise),peak_SI_V=u.max(),
                               ns_before_end=when,width_ps=width))
        ok+=all(passed)
        joint+=all(passed) and clear
        fixed+=clear
    drifts=[]
    pre=[]
    trailing=[]
    for p in (1,2):
        v=data["vmem"+str(p)]
        s,t=np.interp(np.array([FIRST,FIRST+n])*PERIOD,data["time"],v)
        drifts.append(1e6*(t-s))
        a,b=np.interp(np.array([FIRST,FIRST+n-1])*PERIOD+2e-6,data["time"],v)
        pre.append(1e6*(b-a))
        # Match the circuit campaign's average over the last 40 us.
        def mean(slot):
            t,y=segment(cut(data,slot),"vmem"+str(p),
                        (PERIOD-T0-40e-6)/TU,(PERIOD-T0)/TU)
            return np.trapezoid(y,t)/(t[-1]-t[0])
        trailing.append(1e6*(mean(FIRST+n-1)-mean(FIRST-1)))
    pens=[r for r in events if r["writes"]]
    print(case,"slots",n,"one FIRE and read",ok,"no SI",fixed,"all conditions",joint)
    print("  Exit clock",*(f"{v:.2f}" for v in grid),
          "max absolute slip",f"{max(abs(r['slip']) for r in events):.6f}",
          "min room",f"{min(r['room'] for r in events):.6f}",
          "min after input",f"{min(r['after'] for r in events):.6f}",
          "min V margin",f"{min(r['volts'] for r in events):.6f}")
    print("  Peak SI (V)",f"{max(r['peak_SI_V'] for r in events):.5f}",
          "end minus start, Vmem1 and Vmem2 (uV)",*(f"{v:.4f}" for v in drifts))
    print("  Pre-stimulus Vmem changes from first to last slot (uV)",*(f"{v:.4f}" for v in pre))
    print("  Last 40 us mean change vs simultaneous reference (uV)",*(f"{v:.4f}" for v in trailing),
          "per slot (uV)",*(f"{v/n:.4f}" for v in trailing))
    if pens:
        print("  Pulses",sum(r["writes"] for r in pens),"ports",sorted({r['port'] for r in pens}))
        for symbol in ("width_ps","ns_before_end"):
            print("  Range",symbol,*(f"{f(r[symbol] for r in pens):.6f}" for f in (min,max)))
    return events


def main(raw,out):
    all_events=[]
    for case in CASES:
        if (raw/(case+".npz")).is_file():
            all_events+=test_case(raw,case)
    if not all_events:
        raise RuntimeError("No matching traces")
    out.mkdir(exist_ok=True,parents=True)
    with (out/"exit-results.csv").open("w",newline="") as file:
        w=csv.DictWriter(file,fieldnames=all_events[0].keys(),lineterminator="\n")
        w.writeheader()
        for row in all_events:
            w.writerow({k:f"{v:.10g}" if isinstance(v,float) else v for k,v in row.items()})
    if len({r["case"] for r in all_events})!=len(CASES):
        raise SystemExit("Partial evidence only")


if __name__=="__main__":
    if len(sys.argv)!=3:
        raise SystemExit("Pass input trace directory and output directory")
    main(Path(sys.argv[1]),Path(sys.argv[2]))
