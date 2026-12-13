"""Offline checks of the committed summaries. Uses only Python's standard library."""
from collections import defaultdict
from pathlib import Path
from statistics import mean
import csv
import math
import sys
from cases import CASES, PAIRS, schedule

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parent/"supply-port"


def rows(root, file, key):
    groups = defaultdict(list)
    strings = {"run", "arm", "prep_sha256", "left", "right", "case"}
    with (root/file).open(newline="") as src:
        for record in csv.DictReader(src):
            r = {k: v if k in strings else float(v) for k, v in record.items()}
            assert all(math.isfinite(v) for k, v in r.items() if k not in strings)
            groups[r[key]].append(r)
    return groups


def skew(first):
    # First four arrivals have the same gap in ABBA or BAAB order. Taking
    # the difference of the group means cancels a linear drift in trial index.
    a, b, c, d = first[:4]
    assert a["late"] == d["late"] != b["late"] == c["late"]
    assert all(v["gap_us"] == 7.2 and v["fires"] == 1 for v in first[:4])
    return 500*abs(a["fire_us"]+d["fire_us"]-b["fire_us"]-c["fire_us"])


def trigger(rows, prep):
    # Additional retrospective check. Use only the simultaneous reference
    # from preparation, plus quarter and three-quarter nominal gaps.
    assert prep[21]["fires"] == 1
    zero = prep[21]["first_us"]
    margins = []
    for r in rows:
        dt = r["fire_us"]-zero
        decoded = int(dt > 2)+int(dt > 6)
        assert decoded == r["bit1"]+r["bit2"]
        margins.append(min(abs(dt-2), abs(dt-6)))
    return min(margins)


def clocks(row):
    return row["clock1_us"], row["clock2_us"]


def contains(w, centers):
    return all(w[f"lo{i}_us"] < c < w[f"hi{i}_us"] for i, c in enumerate(centers, 1))


def interval(windows, port):
    return max(w[f"lo{port}_us"] for w in windows), min(w[f"hi{port}_us"] for w in windows)


def check_windows(h, test, windows):
    picked = clocks(test[0])
    for r, w in zip(test, windows, strict=True):
        assert r["trial"] == w["trial"] and clocks(r) == picked
        last = max(r["fall1_us"], r["fall2_us"])
        for i in (1, 2):
            assert last+.5-1e-8 <= w[f"lo{i}_us"] < w[f"hi{i}_us"] <= 435.299
        assert contains(w, picked) == r["read"]
    grid = [j*.4 for j in range(1, 251) if all(contains(w, (j*.4, j*.4)) for w in windows)]
    assert len(grid) == h["common_clocks"]
    assert abs(min(grid, default=-1.)-h["first_us"]) < 1e-8
    assert abs(max(grid, default=-1.)-h["last_us"]) < 1e-8


def retime(trials, windows):
    # Post-processing only. Do not move any capture strobe or change its load.
    nominal = clocks(trials["base_k"][0])
    tuned = clocks(trials["reg"][0])
    assert nominal == (44.4, 44.4) and tuned == (34.8, 38.4)
    print("Both orders, seed 2002. Replay with nominal and tuned Kernel R clocks (us)",
          nominal, tuned)
    for name, rev in PAIRS:
        if CASES[rev].reverse:
            w = windows[name]+windows[rev]
            assert len(w) == 64
            counts = [sum(contains(v, c) for v in w) for c in (nominal, tuned)]
            print(f"{name:10} {counts[0]:2}/64  {counts[1]:2}/64")
    print("Open intervals of read centers valid for all trials before reset (us)")
    for name in ("reg", "new_k", "clk_a", "new_c", "rc_a", "new_rc", "feedback", "step_h"):
        print(f"{name:10}", *[f"({a:.4f}, {b:.4f})" for a, b in
                              (interval(windows[name], i) for i in (1, 2))])
    assert interval(windows["reg"], 1)[1] < interval(windows["new_k"], 1)[0]
    assert interval(windows["new_k"], 2)[1] < interval(windows["new_k"], 1)[0]


def check_trial(name, j, v, wanted):
    gap, late = wanted
    assert (j, gap, late) == (v["trial"], v["gap_us"], v["late"])
    ok = True
    for i in (1, 2):
        bit = int(late in (i, 3))
        assert bit == v[f"bit{i}"]
        start, end = v[f"rise{i}_us"], v[f"fall{i}_us"]
        ok &= abs(start-bit*gap) < .02 and abs(end-start-20) < .02
        ok &= min(v[f"level{i}_V"], v[f"room{i}_us"]) > 0
    after = min(v["clock1_us"], v["clock2_us"])-.5-max(v["fall1_us"], v["fall2_us"])
    assert abs(after-v["after_us"]) < 1e-8
    ok &= after > 0
    case = CASES[name]
    if case.arm in ("clocked", "stepped"):
        assert v["clock1_us"] == v["clock2_us"] == 40
        ok &= v["clock_guard_us"] > 0
    else:
        assert v["clock_guard_us"] == -1
    assert (v["peak_si_V"] == -1) == (case.arm in ("rc", "clocked"))
    assert int(ok) == v["read"]
    assert v["fires"] == v["releases"] == 1 and 0 < v["fire_us"] < 435.9
    assert max(v["rise1_us"], v["rise2_us"]) < v["fire_us"] < min(v["fall1_us"], v["fall2_us"])
    assert int(ok and v["peak_si_V"] < .9) == v["ok"]
    # Independent check on mean ballast dissipation, allowing rail ripple.
    avg_i = v["bus_nJ"]/(3.3*440000)
    assert abs(3000*avg_i**2*440000-v["ballast_nJ"]) < .01
    assert 0 < v["load_nJ"] < v["bus_nJ"] and v["shunt_nJ"] > 0


def reference(trials, contrasts):
    old = rows(REFERENCE, "periods.csv", "case")
    matched = rows(REFERENCE, "matched.csv", "case")["regulated2002"]
    for name, oldname in (("reg", "regulated2002"), ("reg_b", "reverse2002")):
        for u, v in zip(trials[name], old[oldname], strict=True):
            assert u["ok"] == v["ok"] and u["late"] == v["late"]
            assert abs(u["fire_us"]-20*v["fire"]) < 1.e-6
            assert abs(u["bus_nJ"]-3.3*.44*v["external_uA"]) < 1.e-5
            for i in (1, 2):
                assert abs(u[f"clock{i}_us"]-20*v[f"clock{i}"]) < 1.e-8
                assert abs(u[f"level{i}_V"]-v[f"margin{i}_V"]) < 1.e-6
    for u, v in zip(contrasts["reg"], matched, strict=True):
        assert abs(u["external_peak_uA"]-v["external_peak_uA"]) < 1.e-6
        assert abs(u["load_peak_uA"]-v["local_load_peak_uA"]) < 1.e-5
    print("PASS  Original 64 trials and 32 supply contrasts agree with supply-port")
    delta = max(abs(a["fire_us"]-20*b["fire"])
                for a, b in zip(trials["reg"][:4], old["gear2002"], strict=True))
    print(f"reg vs archived gear2002   max solver change {1000*delta:.5f} ns")


def report(root):
    runs = rows(root, "runs.csv", "run")
    training = rows(root, "training.csv", "run")
    trials = rows(root, "trials.csv", "run")
    windows = rows(root, "windows.csv", "run")
    pairs = rows(root, "pairs.csv", "left")
    assert set(runs) == set(training) == set(trials) == set(windows) == set(CASES)
    assert set(pairs) == {a for a, _ in PAIRS}
    print("run        pass    last singles   load nJ*   bus nJ   ABBA ns   common clocks")
    for name, case in CASES.items():
        h, = runs[name]
        assert h["arm"] == case.arm and h["seed"] == case.seed and h["trim_V"] == case.trim
        assert 1.75 < h["rail_min_V"] <= h["rail_max_V"] < 1.85
        assert len(h["prep_sha256"]) == 64
        cal, test = training[name], trials[name]
        assert [x["period"] for x in cal] == list(range(22))
        assert cal[0]["fires"] == 0
        assert len(test) == case.trials
        for j, (v, wanted) in enumerate(zip(test, schedule(case), strict=True)):
            check_trial(name, j, v, wanted)
        check_windows(h, test, windows[name])
        passes = int(sum(v["ok"] for v in test))
        assert passes == len(test), name
        single = "".join(str(int(cal[i]["fires"])) for i in (10, 20))
        if case.arm in ("clocked", "rc"):
            assert all(abs(v[f"bias{i}_mV"]-1000*case.bias) < .001 for v in cal for i in (1, 2))
        print(f"{name:10} {passes:2}/{len(test):2}       {single}        "
              f"{mean(v['load_nJ'] for v in test):8.3f}  {mean(v['bus_nJ'] for v in test):8.3f}  "
              f"{skew(test):8.3f}     {int(h['common_clocks']):3}")
    print("* Mean load energy in nJ per full 440 us test cycle, including reset")
    for left, right in PAIRS:
        a, b = runs[left][0], runs[right][0]
        assert a["prep_sha256"] == b["prep_sha256"], (left, right)
        for j, (p, q, r) in enumerate(zip(trials[left], trials[right], pairs[left], strict=True)):
            assert r["right"] == right and r["trial"] == j
            flip = CASES[right].reverse and j < 24
            assert q["late"] == (3-p["late"] if flip else p["late"])
            assert abs(r["fire_ns"]-1000*abs(p["fire_us"]-q["fire_us"])) < 1.e-6
            for key in ("load", "external"):
                assert 0 <= r[key+"_mean_abs_uA"] <= r[key+"_peak_uA"]
        first = pairs[left][:24]
        print(f"{left} vs {right}   {len(first)} periods, max changes "
              f"{max(v['fire_ns'] for v in first):.5f} ns, "
              f"{1000*max(v['external_peak_uA'] for v in first):.5f} nA")
    reference(trials, pairs)
    retime(trials, windows)
    # Contrast the same sequence with and without a conducting write path.
    for name, misses in (("reg", (4, 4)), ("off_a", (10, 10)), ("new_k", (3, 4)),
                         ("feedback", (5, 4)), ("step_h", (3, 5))):
        prep = training[name]
        for i, count in enumerate(misses, 1):
            seq = prep[(i-1)*10+1:i*10+1]
            assert [v["fires"] for v in seq] == [0]*count+[1]*(10-count)
            assert all(v[f"writes{i}"] == 1-v["fires"] for v in seq)
            assert all(v[f"writes{3-i}"] == 0 for v in seq)
        print(f"{name} initial misses per port", *misses)
    for name in ("reg", "off_a"):
        h = runs[name][0]
        print(name, "bias change over 32 test periods (uV)",
              *[f"{1000*(h[f'end{i}_mV']-h[f'start{i}_mV']):.3f}" for i in (1, 2)])
    for i in (1, 2):
        key = f"bias{i}_mV"
        assert abs(training["reg"][0][key]-training["off_a"][0][key]) < .001
        assert 5 < training["reg"][0][key]-training["reg"][21][key] < 6
        assert abs(training["off_a"][0][key]-training["off_a"][21][key]) < .01
    shift = [b["fire_us"]-a["fire_us"] for a, b in zip(trials["reg"], trials["off_a"])]
    assert min(shift) > 0
    print(f"FIRE advance with writes enabled over 32 periods (us) "
          f"{min(shift):.6f} to {max(shift):.6f}, mean {mean(shift):.6f}")
    for left, right in (("clk_a", "fine_c"), ("rc_a", "fine_rc")):
        delta = max(abs(a["fire_us"]-b["fire_us"])
                    for a, b in zip(trials[left][:4], trials[right], strict=True))
        print(f"{left} vs {right}   max solver change {1000*delta:.5f} ns")
    for name, rev in PAIRS:
        if not CASES[rev].reverse:
            continue
        a = trials[name]+trials[rev]
        print(f"{name} both orders   {int(sum(v['ok'] for v in a))}/{len(a)}, "
              f"load {mean(v['load_nJ'] for v in a):.4f}, shunt {mean(v['shunt_nJ'] for v in a):.4f}, "
              f"bus {mean(v['bus_nJ'] for v in a):.4f} nJ")
    all_tests = [v for a in trials.values() for v in a]
    assert len(all_tests) == 340
    margin = min(trigger(trials[n], training[n]) for n in CASES)
    print(f"PASS  FIRE after both inputs start and before either ends, "
          f"{len(all_tests)} decoded sums, minimum boundary distance {margin:.5f} us")
    print(f"Read {int(sum(v['read'] for v in all_tests))}/{len(all_tests)}, "
          f"all checks {int(sum(v['ok'] for v in all_tests))}/{len(all_tests)}")
    print("PASS  Recomputed trial flags, energy checks and paired comparisons")


if __name__ == "__main__":
    report(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE)
