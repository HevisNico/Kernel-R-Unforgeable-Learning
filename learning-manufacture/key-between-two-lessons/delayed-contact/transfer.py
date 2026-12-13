"""Transfer the fixed rule from a quiet run to noisy simulations with the same seed."""
import csv
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys
from replay import margin,ticks


def check(base):
    manifest = Path(__file__).with_name("cross.sha256")
    inputs = {}
    for line in manifest.read_text().splitlines():
        sha,name = line.split("  ",1)
        p = base / name
        raw = p.read_bytes()
        if sha256(raw).hexdigest() != sha:
            raise ValueError("unmatched data file "+name)
        inputs[p.name] = list(csv.DictReader(raw.decode().splitlines()))
    assert len(inputs) == 200
    counts = Counter()
    mm = []
    bad = []
    good_sequences = 0
    for s in range(6001,6101):
        quiet = inputs["u%d_train.csv"%s]
        noisy = inputs["t%d_train.csv"%s]
        for port in ("1","2"):
            first = next(row for row in quiet if row["port"]==port)
            calibration = ticks(first["entry"+port])
            tab = [row for row in noisy if row["port"]==port]
            assert len(tab)==10
            passed = 0
            for row in tab:
                a = ticks(row["entry"+port])
                b = ticks(row["exit"+port])
                valid = 0<a<b
                m = margin(a,b,calibration+5100)
                hit = valid and calibration>0 and m>0
                counts["valid"] += int(valid)
                counts["nominal"] += int(valid and margin(a,b,22900)>0)
                counts["cal"] += int(hit)
                passed += int(hit)
                if valid:
                    mm.append(m)
                if not hit:
                    bad.append((s,port,row["pulse"],calibration,a,b,m))
            good_sequences += int(passed==10)
    print("Different simulation runs matched by device seed. No paired-traffic recordings.")
    print("100 device seeds. First quiet entry on each of 200 ports used for calibration.")
    print("Valid noisy single-port rows",counts["valid"],"of 2000")
    print("Nominal pass",counts["nominal"],"calibrated pass",counts["cal"])
    print("Port sequences passing every row",good_sequences,"of 200")
    print("Minimum calibrated margin in 1e-4 units",min(mm))
    print("Calibrated failures",len(bad))
    if bad:
        print("First five (seed, port, row, calibration entry, entry, exit, margin)")
        for r in bad[:5]:
            print(*r)


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Use assertions and pass the pinned research/circuit directory")
    check(Path(sys.argv[1]))
