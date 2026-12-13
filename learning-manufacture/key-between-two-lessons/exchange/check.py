"""Offline checks for the matched SKY130 reductions. Standard library only."""
import csv
import math
from pathlib import Path
import re
from statistics import mean
import sys
from design import ARCHIVED, SOURCES, SITES, masks, pairs

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent/"one-sample"))
from plan import schedule
sys.path.insert(0, str(ROOT.parent/"physical-control"))
from cases import CASES


def table(folder, name, keys):
    result = {}
    with (folder/name).open(newline="") as stream:
        for record in csv.DictReader(stream):
            row = {}
            for k, v in record.items():
                if k in ("arm", "prep", "prefix", "run"):
                    if k in ("prep", "prefix"):
                        assert re.fullmatch("[a-f0-9]{64}", v)
                    row[k] = v
                else:
                    value = float(v)
                    assert math.isfinite(value)
                    row[k] = int(value) if value.is_integer() else value
            idx = tuple(row[k] for k in keys)
            assert idx not in result, idx
            result[idx] = row
    return result


def near(x, y, tol=1e-8):
    assert math.isclose(x, y, abs_tol=tol, rel_tol=1e-8), (x, y)


def load(folder):
    cases = table(folder, "cases.csv", ["arm", "mask"])
    pulse = table(folder, "periods.csv", ["arm", "mask", "trial"])
    swaps = table(folder, "swaps.csv", ["arm", "a", "b"])
    effects = table(folder, "effects.csv", ["arm", "term"])
    ref = table(ROOT.parent/"one-sample", "readings.csv", ["run", "trial"])
    expected = {(arm, m) for arm in SOURCES for m in masks(arm)}
    assert set(cases) == expected
    assert set(pulse) == {(arm, m, j) for arm, m in expected for j in range(17)}
    assert set(swaps) == {(arm, a, b) for arm in SOURCES for a, b, j in pairs(arm)}
    assert set(effects) == {(arm, j) for arm in ("learn", "fixed") for j in range(1, 8)}
    for arm, source in SOURCES.items():
        start = cases[arm, 0]
        for m in masks(arm):
            case = cases[arm, m]
            assert case["prep"] == start["prep"] and case["seed"] == CASES[source].seed
            assert 1.79 < case["low_V"] < case["high_V"] < 1.81
            assert 0 <= case["isolated"] <= 20 and case["points"] > 0
            assert all(case[k] == start[k] for k in
                       ("isolated", "bias1_mV", "bias2_mV", "reference_us"))
            for j, (gap, v) in enumerate(schedule(False)):
                row = pulse[arm, m, j]
                if m != 9 and j in SITES and (m >> SITES.index(j)) & 1:
                    v = 3-v
                assert (v, gap) == (row["label"], row["gap_us"])
                assert row["private"] == 1 and row["flag"] in (0, 1)
                assert 0 < row["load_nJ"] < row["bus_nJ"]
                assert 0 < row["fire_us"] < 20
                # Retrospective two-boundary rule from physical-control.
                late = row["fire_us"]-case["reference_us"]
                assert int(late > 2)+int(late > 6) == v.bit_count()
                if not m and arm in ARCHIVED:
                    old = ref[ARCHIVED[arm], j]
                    assert row["flag"] == old["bit"]
                    for key in ("label", "gap_us", "fire_us", "load_nJ", "bus_nJ"):
                        near(row[key], old[key], 1e-5)
        for a, b, site in pairs(arm):
            pair = swaps[arm, a, b]
            assert pair["trial"] == site
            assert all(pair[k] >= 0 for k in pair if k.endswith(("_ns", "_nA")))
            assert pair["peak_nA"] <= pair["now_nA"] and pair["final_nA"] <= pair["later_nA"]
            near(pair["total_nA"], math.hypot(pair["now_nA"], pair["later_nA"]))
            shifts = [abs(pulse[arm, a, j]["fire_us"]-pulse[arm, b, j]["fire_us"])*1000
                      for j in range(17)]
            assert not any(shifts[:site])
            near(shifts[site], pair["fire_ns"], 2e-7)
            near(max(shifts[site+1:]), pair["later_ns"], 2e-7)
    for arm in ("learn", "fixed"):
        # Walsh coefficients of the complete FIRE-time vector from the CSV.
        for term in range(1, 8):
            row = effects[arm, term]
            assert row["order"] == term.bit_count()
            z = [sum((-1)**((term & m).bit_count())*pulse[arm, m, j]["fire_us"]*125
                     for m in range(8)) for j in range(17)]
            near(math.hypot(*z), row["timing_ns"], 5e-7)
        # Each squared edge norm averaged over one direction in the cube
        # equals four times the energy of terms involving that variable.
        for bit in (1, 2, 4):
            observed = mean(swaps[arm, a, a ^ bit]["total_nA"]**2
                            for a in range(8) if not a & bit)
            predicted = 4*sum(effects[arm, term]["bus_nA"]**2
                              for term in range(1, 8) if term & bit)
            near(observed, predicted)
    return cases, pulse, swaps, effects


def report(folder):
    cases, pulse, swaps, effects = load(folder)
    print("Circuit   Firing   Correct    Load nJ    FIRE ns     Now nA   Later nA   Total nA")
    for arm in SOURCES:
        rows = [v for v in pulse.values() if v["arm"] == arm]
        fail = [v for v in rows if v["flag"] != int(v["label"] in (1, 2))]
        assert [(v["mask"], v["trial"]) for v in fail] == (
            [(m, j) for m in (0, 8) for j in (8, 12)] if arm == "off" else [])
        c = cases[arm, 0]
        p = swaps[arm, 0, 8]
        print(f"{arm:8s} {c['isolated']:3d}/20    {len(rows)-len(fail):3d}/{len(rows):<3d} "
              f"{mean(v['load_nJ'] for v in rows):10.4f}  {p['fire_ns']:9.4f} "
              f"{p['now_nA']:10.4f} {p['later_nA']:10.4f} {p['total_nA']:10.4f}")
    for arm in ("learn", "fixed", "fixedG"):
        control = swaps[arm, 0, 9]
        print(f"{arm:8s} unchanged drive, FIRE {control['fire_ns']:.6g} ns, "
              f"full bus norm {control['total_nA']:.4f} nA")
    for arm in ("learn", "fixed"):
        rows = [effects[arm, i] for i in range(1, 8)]
        for field in ("timing_ns", "bus_nA"):
            total = sum(v[field]**2 for v in rows)
            partial = sum(v[field]**2 for v in rows if v["order"] > 1)
            print(f"{arm:8s} {field:9s} fraction of variation above first order {partial/total:.6g}")
    print(f"PASS  {len(cases)} runs, {len(pulse)} private reads and reference decodes")
    print(f"PASS  {len(swaps)-3} single exchanges, three unchanged drives, two cubes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    report(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT)
