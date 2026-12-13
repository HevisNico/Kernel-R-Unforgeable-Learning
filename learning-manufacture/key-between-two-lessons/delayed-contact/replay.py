"""Exploratory time translation of published SKY130 single-port event intervals.

Usage: python3 -B replay.py /path/to/kernel-R/research/circuit/results
Only committed digests are read. The paired arrivals are counterfactual.
"""
import csv
from collections import Counter
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import sys


def ticks(s):
    v = Decimal(s)*10000
    assert v.is_finite()
    return v


def margin(entry, end, read):
    # All times in 1/10000 native units. Both pulses are over. The early
    # window must have ended and the late window must contain the sample.
    # Gap ranges from .37 to .41. Sampling offset is within .025.
    return min(read-13700, read-end, read-4100-entry, 3700+end-read)-250


def replay(folder):
    manifest = Path(__file__).with_name("inputs.sha256")
    stats = {k:Counter() for k in ("mc","nz","pvt","nom","all")}
    margins = []
    bad = []
    traces = {}
    for line in manifest.read_text().splitlines():
        checksum,name = line.split("  ",1)
        path = folder / name
        raw = path.read_bytes()
        if sha256(raw).hexdigest() != checksum:
            raise ValueError("unmatched data file "+name)
        group = name.split("_")[0].split(".")[0]
        counters = stats[group], stats["all"]
        for z in counters:
            z["files"] += 1
        rows = list(csv.DictReader(raw.decode().splitlines()))
        assert all(row["port"] in ("0","1","2") for row in rows)
        for z in counters:
            z["both"] += sum(row["port"]=="0" for row in rows)
        for port in ("1","2"):
            tab = [row for row in rows if row["port"]==port]
            assert len(tab)>=2
            e0 = ticks(tab[0]["entry"+port])
            for z in counters:
                z["cal"] += 1
            byport = []
            for row in tab[1:]:
                a = ticks(row["entry"+port])
                b = ticks(row["exit"+port])
                ok = 0 < a < b
                m = margin(a,b,e0+5100)
                hit = ok and e0>0 and m>0
                nominal = ok and margin(a,b,22900)>0
                byport.append(hit)
                if ok:
                    margins.append(m)
                if not hit:
                    bad.append((name,port,row["pulse"],e0,a,b,m))
                for z in counters:
                    z["held"] += 1
                    z["invalid"] += int(not ok)
                    z["calibrated"] += int(hit)
                    z["nominal"] += int(nominal)
            traces[name,port] = all(byport)
    print("Counterfactual interval replay from SKY130 simulations")
    print("Group files calibration_rows evaluated_rows nominal_pass calibrated_pass invalid_windows simultaneous_excluded")
    for group,z in stats.items():
        print(group,*(z[k] for k in ("files","cal","held","nominal","calibrated","invalid","both")))
    print("Port sequences passing every evaluated row",sum(traces.values()),"of",len(traces))
    print("Smallest calibrated margin in 1e-4 units",min(margins))
    print("Calibrated failures",len(bad))
    if bad:
        print("First five (file, port, row, calibration entry, entry, exit, margin)")
        for r in bad[:5]:
            print(*r)
    print("No physical order labels or paired power traces were measured here.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Use assertions and pass the pinned circuit/results directory")
    replay(Path(sys.argv[1]))
