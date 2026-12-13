"""Recheck quantities in the report using only committed CSV files."""
from pathlib import Path
import csv
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Enable assertions")


def grouped(name):
    result=defaultdict(list)
    with Path(__file__).with_name(name+".csv").open(newline="") as src:
        for record in csv.DictReader(src):
            key=record.pop("case")
            result[key].append({k:float(v) for k,v in record.items()})
    return result


periods=grouped("periods")
paired=grouped("matched")
assert len(periods)==6 and len(paired)==2
flat=[]
for name,rows in periods.items():
    expected=4 if name.startswith("gear") else 32
    assert len(rows)==expected
    for j,row in enumerate(rows):
        assert j==row["trial"]
        ok=row["fires"]==1 and row["si_rises"]==0 and row["after"]>0
        ok=ok and min(row[k] for k in ("slack1","slack2","margin1_V","margin2_V"))>0
        assert ok==bool(row["ok"])
        assert [row[f"expected{p}"] for p in (1,2)]==[int(row["late"] in (3,p)) for p in (1,2)]
    flat+=rows
    print(name,"passes",int(sum(u["ok"] for u in rows)),"of",len(rows),
          "external bin range (uA)",f"{min(v['external_min_uA'] for v in rows):.7f}",
          f"{max(v['external_max_uA'] for v in rows):.7f}")
assert len(flat)==136
print("Overall",int(sum(r["ok"] for r in flat)),"/",len(flat),"FIREs",int(sum(r["fires"] for r in flat)),
      "steering rises",int(sum(r["si_rises"] for r in flat)))
print("Minimum read and post-input slacks (us)",
      f"{20*min(min(r['slack1'],r['slack2']) for r in flat):.6f}",
      f"{20*min(r['after'] for r in flat):.6f}")
for a,b in (("regulated2002","reverse2002"),("gear2002","gearreverse2002")):
    p=periods[a]
    q=periods[b]
    assert len(p)==len(q)==len(paired[a])
    for j,(u,v,x) in enumerate(zip(p,q,paired[a])):
        assert j==x["trial"] and u["gap"]==v["gap"]
        assert bool(x["split"])==(j<24)
        assert abs(abs(u["fire"]-v["fire"])*20_000-x["FIRE_ns"])<1.e-6
    rows=[r for r in paired[a] if r["split"]]
    load=max(x["local_load_peak_uA"] for x in rows)
    port=max(x["external_peak_uA"] for x in rows)
    print(a,"split peak ratio",f"{load/port:.2f}","peak external (nA)",f"{1000*port:.6f}")
    for k in ("unequal_0.5_uA","unequal_0.1_uA","unequal_0.01_uA","unequal_0.001_uA"):
        print(k,int(sum(x[k] for x in rows)),"of",len(rows)*1100)
with Path(__file__).with_name("first.csv").open(newline="") as stream:
    first=list(csv.DictReader(stream))
assert len(first)==1100
for short,long in (("external","external"),("load","local_load")):
    peak=max(abs(float(v[short+"_first_uA"])-float(v[short+"_reverse_uA"])) for v in first)
    assert abs(paired["regulated2002"][0][long+"_peak_uA"]-peak)<1e-8
print("PASS  Cross-checked the 1100 plotted bin pairs against the first contrast")
