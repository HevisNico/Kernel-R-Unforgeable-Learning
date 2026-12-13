"""Test the revised midpoint rule without re-estimating delays from noisy runs."""
import csv
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import sys
from replay import margin,ticks


def load_inputs(base, manifest):
    for line in Path(__file__).with_name(manifest).read_text().splitlines():
        sha,name = line.split("  ",1)
        p = base / name
        raw = p.read_bytes()
        if sha256(raw).hexdigest() != sha:
            raise ValueError("unmatched data file "+name)
        yield p.name, list(csv.DictReader(raw.decode().splitlines()))


def evaluate(base):
    settings = {}
    groups = defaultdict(list)
    for name,rows in load_inputs(base, "cross.sha256"):
        if name.startswith("u"):
            for port in ("1","2"):
                first = next(row for row in rows if row["port"]==port)
                a,b = (ticks(first[q+port]) for q in ("entry","exit"))
                assert 0 < a < b
                left, right = max(14100,b,4100+a),3700+b
                settings[name[1:5],port] = a+5100,(left+right)/2
        else:
            groups["test"].append((name[1:5],rows))
    assert len(settings)==200
    for name,rows in load_inputs(base, "repeat.sha256"):
        groups[name[:3]].append((name[5:9],rows))
    print("Fixed calibration transferred from the first quiet interval on each port")
    print("Group files evaluated_rows invalid onset_pass midpoint_pass minimum_midpoint_margin_in_units_of_1e-4")
    for group in ("test","r01","r10","r19"):
        data = groups[group]
        assert len(data)==(100 if group=="test" else 52)
        all_m = []
        invalid = 0
        for seed,rows in data:
            for row in rows:
                p = row["port"]
                if p=="0":
                    continue
                assert p in ("1","2")
                a,b = (ticks(row[x+p]) for x in ("entry","exit"))
                if not 0<a<b:
                    invalid+=1
                else:
                    all_m.append([margin(a,b,t) for t in settings[seed,p]])
        print(group, len(data),len(all_m)+invalid,invalid,
              sum(m[0]>0 for m in all_m),sum(m[1]>0 for m in all_m),
              min(m[1] for m in all_m))
    print("These are time translations of recorded comparator intervals. No simultaneous skewed inputs were simulated.")


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Pass a trusted research/circuit directory with assertions enabled")
    evaluate(Path(sys.argv[1]))
