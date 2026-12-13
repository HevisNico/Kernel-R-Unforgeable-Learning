"""Recompute the acceptance counts, slacks and order comparisons from the CSVs."""
import csv
from collections import defaultdict
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def table(root):
    def read(name):
        with (root/name).open(newline="") as src:
            return [{k:(v if k=="case" else float(v)) for k,v in row.items()}
                    for row in csv.DictReader(src)]
    slots=read("paired-results.csv")
    exits=read("exit-results.csv")
    bins=read("vdd-bins.csv")
    rows=defaultdict(list)
    for r in exits:
        rows[r["case"],r["trial"]].append(r)
    assert len(bins)==len(rows)==len(slots)==392
    assert len(exits)==2*len(slots)
    groups=defaultdict(list)
    for s,b in zip(slots,bins):
        k=s["case"],s["trial"]
        assert k==(b["case"],b["trial"])
        obs=rows[k]
        assert [r["port"] for r in obs]==[1,2]
        assert all(r["writes"]==s["writes"+str(int(r["port"]))]
                   and r["one_fire"]==(s["fires"]==1) for r in obs)
        assert [r["port"] for r in obs if r["late"]]==[s["late"]]
        group=("buffered" if k[0].startswith("buf") else
               "exit" if k[0].startswith("exit") else
               "both" if k[0] in ("load2002","noise2002") else "unloaded")
        groups[group].append((s,obs))
    def summarize(label,pairs):
        initial=trained=first_all=both_all=single=passed=0
        for s,obs in pairs:
            fire=s["fires"]==1
            clean=not (s["writes1"] or s["writes2"])
            v=min(s["volts1"],s["volts2"])>0
            revised=min(s["revised_volts1"],s["revised_volts2"])>0
            one=all(r["read"] for r in obs)
            initial+=v
            trained+=revised
            first_all+=v and fire and clean and s["after_pulses"]>0
            both_all+=revised and fire and clean and s["revised_after"]>0
            single+=one
            passed+=one and fire and clean
        p=[u for s,obs in pairs for u in obs]
        print(label,len(pairs),"two latches, first & last",initial,trained,
              "with all checks",first_all,both_all)
        print("  Exit test",single,"with all checks",passed,"SI rises",int(sum(u["writes"] for u in p)))
        print("  Min timing, post-pulse, volts",*(f"{min(u[k] for u in p):.6f}"
                 for k in ("room","after","volts")),"peak SI",f"{max(u['peak_SI_V'] for u in p):.6f}",
              "maximum absolute exit slip",f"{max(abs(u['slip']) for u in p):.6f}")
    for g,items in groups.items():
        summarize(g,items)
    summarize("Initial series",groups["unloaded"]+groups["both"])
    summarize("Rewired series",groups["exit"]+groups["buffered"])
    assert [len(groups[g]) for g in ("unloaded","both","exit","buffered")]==[152,48,120,72]
    print("All trials",len(slots),"single FIREs",sum(s["fires"]==1 for s in slots))
    # Compare reversed schedules at matching indices. Rounding summaries
    # here use the CSV precision. Full precision is retained in paired.txt.
    by_case=defaultdict(list)
    for s,b in zip(slots,bins):
        by_case[s["case"]].append((s,b))
    for c,d in (("mm2001","rev2001"),("mm6083","rev6083"),
                ("exit2001","exitrev2001"),("buf2002","bufrev2002")):
        x,y=by_case[c],by_case[d]
        assert len(x)==len(y)==24
        assert all(s["trial"]==t["trial"] and s["gap"]==t["gap"] and s["late"]!=t["late"]
                   for (s,_),(t,_) in zip(x,y))
        peak=[max(abs(b[k]-v[k]) for k in b if k.startswith("bin"))
              for (_,b),(_,v) in zip(x,y)]
        print(c,d,"peak difference (uA)",f"{min(peak):.5f}",f"{max(peak):.5f}")
        print("  First pair, peak (uA)",f"{peak[0]:.5f}",
              "FIRE shift (ns)",f"{abs(x[0][0]['first_fire']-y[0][0]['first_fire'])*20000:.3f}")


if __name__=="__main__":
    table(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent)
