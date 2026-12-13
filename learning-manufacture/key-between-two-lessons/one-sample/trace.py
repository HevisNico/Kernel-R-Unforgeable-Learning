"""Reduce the seven coupled ngspice traces. Run after circuit.py."""
from pathlib import Path
import sys
import numpy as np
from plan import RUNS, schedule

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"physical-control"))
import measure as ref
from cases import CASES


def rising(w, name, up=True):
    vals = ref.crosses(w["time"], w[name], up)
    assert len(vals) == 1, (name, vals)
    return vals[0]


def reduce_run(base, name):
    source, flip = RUNS[name]
    c = CASES[source]
    inputs = schedule(flip)
    with np.load(base/(name+".npz"), allow_pickle=False) as src:
        assert str(src["name"]) == name and str(src["arm"]) == c.arm
        assert int(src["seed"]) == c.seed and float(src["trim"]) == c.trim
        assert int(src["step"]) == c.step and bool(src["gear"]) == c.gear
        assert np.array_equal(src["inputs"], np.array(inputs))
        d = {k: src[k] for k in src.files if k != "inputs" and src[k].shape}
    t = d["time"]
    assert t[0] == 0 and np.all(np.diff(t) > 0)
    assert all(v.shape == t.shape and np.isfinite(v).all() for v in d.values())
    t *= 1e6
    assert abs(t[-1]-(ref.FIRST+len(inputs))*ref.PERIOD) < 1e-6
    assert 1.79 < d["local"].min() <= d["local"].max() < 1.81
    assert np.max(abs(d["vret#branch"]-d["vbus#branch"])) < 1e-11
    assert np.max(abs((3.3-d["local"])/3000+d["vbus#branch"])) < 1e-11
    _, clocks = ref.prep(d, name, c.arm)
    energy, current = ref.energies(d, len(inputs))
    rows = []
    for j, (gap, label) in enumerate(inputs):
        w = ref.section(d, ref.FIRST+j)
        local, _, _ = ref.trial(w, name, j, clocks, gap, label)
        assert local["ok"] and max(local["rise1_us"], local["rise2_us"]) < local["fire_us"]
        assert local["fire_us"] < min(local["fall1_us"], local["fall2_us"])
        start, stop = rising(w, "eval"), rising(w, "eval", False)
        p, q = rising(w, "holdp"), rising(w, "lagb", False)
        assert q < rising(w, "holdp", False) < rising(w, "lagb")
        assert rising(w, "run") < start < stop < rising(w, "run", False)
        flag = w["flag"]
        tt = w["time"]
        levels = ref.window(tt, flag, 39.5, 40.5)
        bit = int(np.interp(40, tt, flag) > .9)
        assert min((2*bit-1)*(levels-.9)) > 0
        # The latch must clear between periods. Only a selected pulse can set it.
        assert len(ref.crosses(tt, w["setb"], False)) == bit
        assert len(ref.crosses(tt, flag)) == len(ref.crosses(tt, flag, False)) == bit
        assert max(ref.window(tt, flag, -2., 0.)) < .1
        assert max(ref.window(tt, flag, 435.4, 435.8)) < .1
        rows.append(dict(run=name, trial=j, gap_us=gap, label=label, fire_us=local["fire_us"],
                         on_us=p, off_us=q, eval_start_us=start, eval_end_us=stop,
                         bit=bit, low_V=min(levels), high_V=max(levels),
                         read_V=np.interp(40, tt, flag), private_ok=local["ok"],
                         load_nJ=energy["load"][ref.FIRST+j], bus_nJ=energy["bus"][ref.FIRST+j]))
    return rows, ref.digest(d), current["external"]


def run(base):
    data = {n: reduce_run(base, n) for n in RUNS}
    ref.write(base, "readings.csv", [r for p, _, _ in data.values() for r in p])
    pairs = []
    for left, right in (("learner", "opposite"), ("fixed", "inverse")):
        a, ha, ia = data[left]
        b, hb, ib = data[right]
        assert ha == hb
        for j, (u, v) in enumerate(zip(a, b, strict=True)):
            assert u["label"]+v["label"] == 3 and u["bit"] == v["bit"]
            pairs.append(dict(run=left, trial=j, prep=ha,
                              peak_nA=1000*max(abs(ia[j]-ib[j]))))
    ref.write(base, "contrasts.csv", pairs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run(Path(sys.argv[1]))
