"""Reduce the synthetic two-resistor traces. Archive extrema and actual logic flags."""
from collections import defaultdict
import csv
from pathlib import Path
import sys
import numpy as np
from common import PERIOD
from inputs import stimulus, RUNS


def aperture(t, y, start, stop):
    i, j = np.searchsorted(t, (start, stop))
    assert t[0] <= start < stop <= t[-1]
    return np.r_[np.interp(start, t, y), y[i:j], np.interp(stop, t, y)]


def reduce_case(folder, mode, seed):
    plan = stimulus(mode)
    with np.load(folder/f"{mode}-{seed}.npz", allow_pickle=False) as src:
        assert int(src["seed"]) == seed and str(src["mode"]) == mode
        assert np.array_equal(src["inputs"], np.array(plan))
        data = {k: src[k] for k in src.files if k not in ("seed", "mode", "inputs")}
    t = data["time"]*1e6
    assert t[0] == 0 and np.all(np.diff(t) > 0) and abs(t[-1]-len(plan)*PERIOD) < 1e-6
    assert all(v.shape == t.shape and np.isfinite(v).all() for v in data.values())
    groups = defaultdict(list)
    flags = []
    cuts = np.searchsorted(t, np.arange(len(plan)+1)*PERIOD)
    for j, (label, gap, v1, v2) in enumerate(plan):
        s = slice(max(0, cuts[j]-1), cuts[j+1]+1)
        u = t[s]-j*PERIOD

        def gate(name, a=9., b=9.4):
            return aperture(u, data[name][s], a, b)

        def logic(name, expected):
            return min((2*int(expected)-1)*(gate(name)-.9))

        for p, level in enumerate((v1, v2), 1):
            t0 = 4.1 + (gap/10 if label & p else 0)
            assert max(abs(gate(f"in{p}", t0+.1, t0+19.9)-level/100)) < 1e-6
            assert max(abs(gate(f"in{p}", t0-.5, t0-.2))) < 1e-6
            assert max(abs(gate(f"in{p}", t0+20.1, t0+20.4))) < 1e-6
        # The comparator window strictly contains the strobe.
        active = u[data["tick"][s] > .9]
        assert 9.0 < min(active) < 9.15 and 9.25 < max(active) < 9.4
        assert min(gate("tick", 9.15, 9.25)) > .9 and min(gate("run")) > .9
        margin = min(logic("above", label != 3), logic("below", label != 0))
        assert margin > 0
        center = gate("joint")
        output = gate("flag", 39.5, 40.5)
        bit = int(np.interp(40, u, data["flag"][s]) > .9)
        read = min((2*bit-1)*(output-.9))
        reset = max(gate("flag", 48., 49.))
        assert read > 0 and reset < .1
        flags.append(str(bit))
        groups[gap, label].append((min(center), max(center), margin, read, reset, bit))
    rows = []
    for (gap, label), values in sorted(groups.items()):
        lo, hi, compare, read, reset, bits = zip(*values)
        rows.append((mode, seed, gap, label, len(values), sum(bits), min(lo), max(hi),
                     min(compare), min(read), max(reset)))
    return rows, "".join(flags)


def main(folder):
    with (folder/"shared.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow("mode seed gap_100ns label count ones low_V high_V logic_V read_V reset_V".split())
        for mode, seed in RUNS:
            rows, flags = reduce_case(folder, mode, seed)
            for record in rows:
                writer.writerow([f"{v:.12g}" if isinstance(v, np.floating) else v for v in record])
            if mode == "session":
                (folder/"flags.txt").write_text(
                    "".join(flags[i:i+80]+"\n" for i in range(0, len(flags), 80)))
            print(mode, seed, len(flags), flags.count("1"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(Path(sys.argv[1]))
