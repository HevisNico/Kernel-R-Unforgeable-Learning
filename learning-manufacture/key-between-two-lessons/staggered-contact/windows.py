"""Cross-check first-rise intervals in the simultaneous two-port records.

No waveform synthesis. Read only the pinned public data. Times use integer
ticks of 0.00001 simulation unit, then double ticks for half-width margins.
"""
import csv
from collections import Counter
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

DIGESTS = {
    "repeat": "9793f44c503ea83567b26388507e79e9c6112d2b85d16dba10cf89fc6695988b",
    "inputs": "3f1535512d54bb5ee912e9a1999ddfb0241b359c36c51cca33b9d719e890a441",
    "cross": "1aaf881dac44a01010b08240935869624320e8159cc543a1a2215b596214d3fb",
}


def rows(base, data, name):
    manifest = (base/"delayed-contact"/(name+".sha256")).read_bytes()
    assert sha256(manifest).hexdigest() == DIGESTS[name]
    for line in manifest.decode().splitlines():
        digest, rel = line.split("  ", 1)
        path = (data/"results" if name == "inputs" else data) / rel
        raw = path.read_bytes()
        assert sha256(raw).hexdigest() == digest
        yield path.name, list(csv.DictReader(raw.decode().splitlines()))


def tick(v):
    x = Decimal(v)*100000
    assert x.is_finite() and x == int(x)
    return int(x)


def interval(row, p):
    a, b = [tick(row[v+p]) for v in ("entry", "exit")]
    assert 0 < a < b
    return a, b


def analyze(name, runs):
    stat = Counter()
    room, drifts, overlap, trues, wide = [], [], [], [], []
    revised, exit_only, exit_drifts, exit_bases = [], [], [], []
    for case, train, test in runs:
        both = [r for r in test if r["port"] == "0"]
        assert len(both) == 1 and both[0] == test[-1]
        last = both[0]
        stat["files"] += 1
        stat["fired"] += int(last["fired"])
        stat["second"] += int(last["second_rise"])
        starts, ends, pass_pair = [], [], True
        for p in ("1", "2"):
            quiet = next(r for r in train if r["port"] == p)
            a0, b0 = interval(quiet, p)
            # PR 64 midpoint, fixed using only the first single-port row.
            s2 = max(141000, b0, a0+41000)+b0+37000
            # Closest 0.02-unit clock tick, ties upward.
            g = ((s2+2000)//4000)*2000
            singles = [r for r in test if r["port"] == p]
            aa, bb = interval(singles[-1], p)
            a, b = interval(last, p)
            starts.append(a)
            ends.append(b)
            drifts.append(max(abs(aa-a), abs(bb-b)))
            stat["steered"] += int(last["steered"+p])
            # Both pulses start at zero in the measured row. At g-.39 we
            # require a bracket with +/- .045 uncertainty, and at g the
            # first exit must be past even for a sample .025 early.
            early = g-39000
            inside = min(early-a, b-early)-4500
            past = g-b-2500
            margin = min(inside, past, early-100000-4500)
            exact2 = min(s2-2*a-82000, 2*b+74000-s2,
                         s2-2*b, s2-282000)-5000
            # Wider gap and a 0.02-grid midpoint for the routing variant.
            g2 = (a0+b0+80000+2000)//4000*2000
            wide.append(min(g2-44000-a, b+36000-g2, g2-b, g2-144000)-2500)
            # Recalibration on the last single-port stimulus before the pair.
            a1,b1 = interval(next(r for r in reversed(train) if r["port"]==p),p)
            g3 = (a1+b1+80000+2000)//4000*2000
            revised.append(min(g3-44000-a, b+36000-g3, g3-b, g3-144000)-2500)
            # Exit-latch solution. Sample halfway through the minimum gap.
            b_clock = ((b1+18000+1000)//2000)*2000
            exit_only.append(min(b_clock-b,b+36000-b_clock,b_clock-144000)-2500)
            exit_drifts.append(abs(b-b1))
            exit_bases.append(b1)
            trues.append(exact2)
            room.append(margin)
            stat["ports"] += 1
            stat["inside"] += inside > 0
            stat["after"] += past > 0
            stat["positive"] += margin > 0
            stat["exact"] += exact2 > 0
            pass_pair &= margin > 0
        overlap.append(min(ends)-max(starts))
        stat["pair"] += pass_pair
    print(name, "files", stat["files"], "joint fires", stat["fired"],
          "second rises", stat["second"], "steered ports", stat["steered"])
    print("  Ports", stat["ports"], "continuous passes", stat["exact"],
          "grid passes", stat["positive"], "both grid passes", stat["pair"])
    print("  Min margin (continuous, grid)", f"{min(trues)/200000:.6f}",
          f"{min(room)/100000:.6f}", "max change from previous same-port interval",
          f"{max(drifts)/100000:.6f}")
    print("  Common two-port interval, positive", sum(x > 0 for x in overlap),
          "of", len(overlap), "minimum width", f"{min(overlap)/100000:.6f}")
    print("  Wider interval [0.36,0.44], grid passes", sum(m > 0 for m in wide),
          "of", len(wide), "min margin", f"{min(wide)/100000:.6f}")
    print("  Last single calibration, wider interval, grid passes", sum(m > 0 for m in revised),
          "of",len(revised),"min margin",f"{min(revised)/100000:.6f}")
    print("  Exit alone, grid passes", sum(m > 0 for m in exit_only),
          "of",len(exit_only),"min margin", f"{min(exit_only)/100000:.6f}",
          "max absolute exit deviation",f"{max(exit_drifts)/100000:.6f}",
          "min trained exit",f"{min(exit_bases)/100000:.6f}")
    assert min(revised)>0 and min(exit_only)>0
    assert min(room) > 0 and min(wide) > 0 and not stat["steered"]
    assert stat["fired"] == stat["files"] and not stat["second"]
    return stat, min(room)


def single_stress(label, runs):
    # This transfer checks the exit time only, even before training finishes.
    # These are single-port rows, some intentionally silent and writing.
    checks=[]
    for name, reference, test in runs:
        for row in test:
            port=row["port"]
            assert port in ("1","2")
            b=interval(row,port)[1]
            b1=interval(next(x for x in reversed(reference) if x["port"]==port),port)[1]
            g=((b1+18000+1000)//2000)*2000
            slack=min(g-b,b+36000-g,g-144000)-2500
            checks.append((slack,name,port,abs(b-b1),int(row["fired"])))
    assert len(checks)==539 and min(checks)[0]>0
    print(label, "single-port exit checks",sum(x[0]>0 for x in checks),"of",len(checks),
          "min slack",f"{min(checks)[0]/100000:.6f}",
          "max absolute exit deviation",f"{max(x[3] for x in checks)/100000:.6f}",
          "limiting trace and port",*min(checks)[1:3],"fires",sum(x[4] for x in checks))


def main(base, data):
    raw = list(rows(base, data, "inputs"))
    train = {n[1:5]: r for n, r in rows(base, data, "cross") if n.startswith("u")}
    test = {n[1:5]: r for n, r in rows(base, data, "cross") if n.startswith("t")}
    assert len(raw) == 127 and len(train) == len(test) == 100 and train.keys() == test.keys()
    analyze("Original campaign", [(n, r, r) for n, r in raw])
    analyze("Quiet calibration to noisy test", [(n, train[n], test[n]) for n in sorted(test)])
    repeat=list(rows(base,data,"repeat"))
    assert len(repeat)==156
    for label in ("r01","r10","r19"):
        cases=[(n,train[n[5:9]],v) for n,v in repeat if n.startswith(label)]
        assert len(cases)==52
        single_stress(label,cases)
    print("The archive contains simultaneous and single-port dates, without staggered inputs.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Pass key-between-two-lessons and kernel-R/research/circuit")
    main(*map(Path, sys.argv[1:]))
