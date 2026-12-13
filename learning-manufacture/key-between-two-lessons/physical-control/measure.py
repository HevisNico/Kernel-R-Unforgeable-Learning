"""Reduce transient archives to sampled timing, energy and supply checks."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import numpy as np

from cases import CASES, PAIRS, schedule

PERIOD, START, FIRST = 440., 4.1, 22
THRESHOLD, HALF = .9, .5
GRID = np.arange(1, 251)*.4
RESET = PERIOD-START-.101   # first reset ramp in paired.clocks


def crosses(t, y, rising=True):
    s = y-THRESHOLD if rising else THRESHOLD-y
    i = np.flatnonzero((s[:-1] < 0) & (s[1:] >= 0))
    return t[i]-s[i]*(t[i+1]-t[i])/(s[i+1]-s[i])


def window(t, y, lo, hi):
    assert t[0] <= lo and hi <= t[-1]
    left, right = np.searchsorted(t, (lo, hi))
    return np.r_[np.interp(lo, t, y), y[left:right], np.interp(hi, t, y)]


def mean(t, y, edges):
    """Trapezoid integral of linearly interpolated samples over each bin."""
    assert t[0] <= edges[0] and t[-1]+1e-6 >= edges[-1]
    cumul = np.r_[0., np.cumsum((y[1:]+y[:-1])*np.diff(t)*.5)]
    i = np.clip(np.searchsorted(t, edges, side="right")-1, 0, len(t)-1)
    val = cumul[i]+(edges-t[i])*(y[i]+np.interp(edges, t, y))*.5
    return np.diff(val)/np.diff(edges)


def aperture(t, y, bit, clock):
    # Evaluate the entire one-microsecond window on the saved interpolant.
    signed = (2*bit-1)*(window(t, y, clock-HALF, clock+HALF)-THRESHOLD)
    edges = np.r_[crosses(t, y), crosses(t, y, False)]
    room = min(abs(edges-clock), default=PERIOD)-HALF
    grid = (np.interp(GRID, t, y)-THRESHOLD)*(2*bit-1) > 0
    for edge in edges:
        grid &= abs(GRID-edge) > HALF
    return signed.min(), room, grid


def centers(t, y, bit, last):
    """Open interval of good read centers after both pulses and before reset."""
    assert not np.any(y == THRESHOLD)
    edges = np.sort(np.r_[crosses(t, y), crosses(t, y, False)])
    cuts = np.r_[last, edges[(edges > last) & (edges < RESET)], RESET]
    good = [(a+HALF, b-HALF) for a, b in zip(cuts, cuts[1:])
            if b-a > 2*HALF and (np.interp((a+b)/2, t, y) > THRESHOLD) == bit]
    # Never span a hole by storing only the outer endpoints.
    assert len(good) == 1, good
    return good[0]


def section(d, j):
    t = d["time"]
    i, k = np.searchsorted(t, (j*PERIOD, (j+1)*PERIOD))
    idx = slice(max(0, i-1), min(len(t), k+1))
    w = {name: v[idx] for name, v in d.items()}
    w["time"] = t[idx]-j*PERIOD-START
    return w


def digest(d):
    """Pre-test history, including solver times. Compare only within a topology."""
    h = sha256()
    selection = d["time"] < FIRST*PERIOD
    for key in sorted(d):
        h.update(key.encode())
        h.update(d[key][selection].astype("<f8").tobytes())
    return h.hexdigest()


def read(path, case):
    arm = case.arm
    names = ["time", "p", "vmem1", "vmem2", "x1.sen", "x2.sen", "late1", "late2",
             "local", "tank", "vdd#branch", "vbus#branch", "vret#branch", "vsink#branch"]
    if arm in ("learned", "blocked", "stepped"):
        names.extend(["x1.si", "x2.si"])
    if arm in ("clocked", "stepped"):
        names.append("strobe")
    with np.load(path, allow_pickle=False) as src:
        assert int(src["seed"]) == case.seed and float(src["trim"]) == case.trim
        assert int(src["step"]) == case.step and bool(src["gear"]) == case.gear
        assert not bool(src.get("noise", src.get("noisy", False)))
        assert float(src["bus"]) == 3.3 and str(src.get("arm", "learned")) == arm
        assert bool(src.get("activity", False)) == case.activity
        assert float(src.get("bias", .3841)) == case.bias
        expected = np.array(schedule(case))
        assert np.allclose(src["plan"]*[20., 1.], expected, atol=1e-10, rtol=0.)
        d = {name: src[name] for name in names}
    t = d["time"]
    assert t[0] == 0 and np.all(np.diff(t) > 0)
    assert all(v.shape == t.shape and np.isfinite(v).all() for v in d.values())
    t *= 1e6
    assert abs(t[-1]-(FIRST+case.trials)*PERIOD) < 1e-6
    assert np.max(abs(d["vret#branch"]-d["vbus#branch"])) < 1e-11
    assert np.max(abs((3.3-d["local"])/3000+d["vbus#branch"])) < 1e-11
    return d


def prep(d, name, arm):
    rows = []
    clocks = []
    for j in range(FIRST):
        w = section(d, j)
        t = w["time"]
        fires = crosses(t, w["p"])
        row = dict(run=name, period=j, fires=len(fires),
                   first_us=fires[0] if len(fires) else -1.)
        for port in (1, 2):
            # Stored bias at the end of each cycle, averaged over 40 us.
            row[f"bias{port}_mV"] = 1000*mean(t, w[f"vmem{port}"],
                                             [PERIOD-START-40, PERIOD-START])[0]
            key = f"x{port}.si"
            row[f"writes{port}"] = len(crosses(t, w[key])) if key in w else -1
        if j in (10, 20):
            if arm in ("clocked", "stepped"):
                clocks.append(40.)
            else:
                edge = crosses(t, w[f"late{j//10}"], False)
                assert len(edge) == 1, (name, j, edge)
                clocks.append(round((edge[0]+3.6)/.4)*.4)
        rows.append(row)
    return rows, clocks


def energies(d, n):
    t = d["time"]
    edges = np.arange(FIRST+n+1)*PERIOD
    v = d["local"]
    # Times in us, currents in A. V * A * us * 1000 gives nJ.
    power = {"bus": -3.3*d["vbus#branch"], "load": v*d["vdd#branch"],
             "shunt": v*d["vsink#branch"], "ballast": (v-3.3)*d["vbus#branch"]}
    e = {k: PERIOD*1000*mean(t, a, edges) for k, a in power.items()}
    e["tank"] = 5000*np.diff(np.interp(edges, t, d["tank"])**2)
    bins = np.linspace(FIRST*PERIOD, (FIRST+n)*PERIOD, 1100*n+1)
    current = {k: mean(t, a*1e6, bins).reshape(n, 1100) for k, a in
               (("external", -d["vbus#branch"]), ("load", d["vdd#branch"]))}
    return e, current


def trial(w, name, j, clocks, gap, late):
    t = w["time"]
    fire = crosses(t, w["p"])
    release = crosses(t, w["p"], False)
    active = "x1.si" in w
    si = max(max(w[f"x{i}.si"]) for i in (1, 2)) if active else -1.
    row = dict(run=name, trial=j, gap_us=gap, late=late, fires=len(fire),
               releases=len(release), fire_us=fire[0] if len(fire) else -1., peak_si_V=si)
    last = -1.
    valid = True
    grid = np.ones(len(GRID), dtype=bool)
    gate = []
    if "strobe" in w:
        up, down = crosses(t, w["strobe"]), crosses(t, w["strobe"], False)
        assert len(up) == len(down) == 1
        a, b = up[0], down[0]
    for i, clock in enumerate(clocks, 1):
        bit = int(late in (i, 3))
        y = w[f"x{i}.sen"]
        rises, falls = crosses(t, y), crosses(t, y, False)
        assert len(rises) == len(falls) == 1
        u, v = rises[0], falls[0]
        valid &= abs(u-gap*bit) < .02 and abs(v-u-20) < .02
        last = max(last, v)
        if "strobe" in w:
            gate.append(min(a-u, v-b) if bit else a-v)
        margin, room, allowed = aperture(t, w[f"late{i}"], bit, clock)
        grid &= allowed
        row.update({f"rise{i}_us": u, f"fall{i}_us": v, f"clock{i}_us": clock,
                    f"bit{i}": bit, f"level{i}_V": margin, f"room{i}_us": room})
        valid &= margin > 0 and room > 0
    row["clock_guard_us"] = min(gate) if gate else -1.
    row["after_us"] = min(clocks)-HALF-last
    row["read"] = int(valid and row["after_us"] > 0 and (not gate or min(gate) > 0))
    pulse = (len(fire) == len(release) == 1 and 0 < fire[0] < release[0] < PERIOD-START)
    row["ok"] = int(row["read"] and pulse and si < THRESHOLD)
    grid &= GRID-HALF > last
    limits = dict(run=name, trial=j)
    joint = np.ones(len(GRID), dtype=bool)
    for i in (1, 2):
        a, b = centers(t, w[f"late{i}"], row[f"bit{i}"], last)
        limits[f"lo{i}_us"], limits[f"hi{i}_us"] = a, b
        joint &= (a < GRID) & (GRID < b)
        assert (a < clocks[i-1] < b) == (row[f"level{i}_V"] > 0 and
                                        last+HALF < clocks[i-1] < RESET-HALF)
    assert np.array_equal(grid, joint)
    return row, grid, limits


def inspect(root, name):
    case = CASES[name]
    d = read(root/(name+".npz"), case)
    training, clocks = prep(d, name, case.arm)
    e, current = energies(d, case.trials)
    rows = []
    windows = []
    common = np.ones(len(GRID), dtype=bool)
    for j, (gap, late) in enumerate(schedule(case)):
        row, allowed, limits = trial(section(d, j+FIRST), name, j, clocks, gap, late)
        windows.append(limits)
        common &= allowed
        row.update({k+"_nJ": value[FIRST+j] for k, value in e.items()})
        rows.append(row)
    digest0 = digest(d)
    headers = dict(run=name, arm=case.arm, seed=case.seed, trim_V=case.trim, points=len(d["time"]),
                   rail_min_V=d["local"].min(), rail_max_V=d["local"].max(),
                   prep_bus_nJ=e["bus"][:FIRST].sum(), prep_load_nJ=e["load"][:FIRST].sum(),
                   common_clocks=int(sum(common)), first_us=min(GRID[common], default=-1.),
                   last_us=max(GRID[common], default=-1.), prep_sha256=digest0)
    for i in (1, 2):
        memory = d[f"vmem{i}"]
        start = np.interp(FIRST*PERIOD, d["time"], memory)
        headers[f"start{i}_mV"] = start*1000
        headers[f"end{i}_mV"] = memory[-1]*1000
    print(name, "reads", sum(v["read"] for v in rows), "complete", sum(v["ok"] for v in rows),
          "of", len(rows), "clocks", clocks, "common", sum(common),
          "load nJ", round(e["load"][FIRST:].mean(), 5), flush=True)
    return headers, training, rows, current, windows


def compare(left, right, runs):
    h, _, base, a, _ = runs[left]
    g, _, other, b, _ = runs[right]
    assert len(base) == len(other)
    print(left, right, "identical saved preparation", h["prep_sha256"] == g["prep_sha256"])
    rows = []
    for j, (p, q) in enumerate(zip(base, other)):
        diff = dict(left=left, right=right, trial=j, fire_ns=1000*abs(p["fire_us"]-q["fire_us"]))
        for key in a:
            delta = abs(a[key][j]-b[key][j])
            diff[key+"_peak_uA"] = max(delta)
            diff[key+"_mean_abs_uA"] = np.mean(delta)
        rows.append(diff)
    return rows


def write(out, filename, rows):
    with (out/filename).open("w", newline="") as stream:
        w = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
        w.writeheader()
        for row in rows:
            w.writerow({k: f"{v:.12g}" if isinstance(v, (float, np.floating)) else v
                        for k, v in row.items()})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archives", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True)
    runs = {name: inspect(args.archives, name) for name in CASES}
    write(args.out, "runs.csv", [v[0] for v in runs.values()])
    write(args.out, "training.csv", [r for v in runs.values() for r in v[1]])
    write(args.out, "trials.csv", [r for v in runs.values() for r in v[2]])
    write(args.out, "windows.csv", [r for v in runs.values() for r in v[4]])
    write(args.out, "pairs.csv", [r for a, b in PAIRS for r in compare(a, b, runs)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
