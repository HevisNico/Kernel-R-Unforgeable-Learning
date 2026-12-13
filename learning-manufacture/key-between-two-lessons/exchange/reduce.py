"""Reduce transient archives to public pulse and exchange measurements."""
from hashlib import sha256
from pathlib import Path
import math
import sys
import numpy as np
from design import ARCHIVED, SOURCES, masks, pairs
from experiment import CASES, inputs
import measure as ref


def norm(v):
    return float(np.sqrt(np.sum(v*v)))


def prefix(d, index):
    # Include the time mesh and every saved signal strictly before the period.
    before = d["time"] < (ref.FIRST+index)*ref.PERIOD
    h = sha256()
    for k in sorted(d):
        h.update(k.encode())
        h.update(d[k][before].astype("<f8").tobytes())
    return h.hexdigest()


def read(folder, arm, mask):
    cfg = CASES[SOURCES[arm]]
    plan = inputs(mask)
    with np.load(folder/f"{arm}-{mask}.npz", allow_pickle=False) as src:
        assert str(src["name"]) in ({arm, ARCHIVED.get(arm)} if not mask else {arm})
        assert int(src["seed"]) == cfg.seed and str(src["arm"]) == cfg.arm
        assert float(src["trim"]) == cfg.trim
        assert int(src["step"]) == (100 if arm.endswith("G") else 200)
        assert bool(src["gear"]) == arm.endswith("G")
        assert np.array_equal(src["inputs"], np.array(plan))
        d = {k: src[k] for k in src.files if k not in
             {"inputs", "arm", "name", "seed", "trim", "step", "gear"}}
    t = d["time"]
    t *= 1e6
    end = (ref.FIRST+len(plan))*ref.PERIOD
    assert t[0] == 0 and np.all(np.diff(t) > 0) and abs(t[-1]-end) < 1e-6
    assert all(v.shape == t.shape and np.isfinite(v).all() for v in d.values())
    assert 1.79 < d["local"].min() <= d["local"].max() < 1.81
    assert np.max(abs(d["vret#branch"]-d["vbus#branch"])) < 1e-11
    assert np.max(abs((3.3-d["local"])/3000+d["vbus#branch"])) < 1e-11
    prep, clocks = ref.prep(d, arm, cfg.arm)
    energy, _ = ref.energies(d, len(plan))
    # Center before integration. Differences remove the constant exactly
    # in real arithmetic. Each period has 1,100 bins of 400 ns.
    edges = np.linspace(ref.FIRST*ref.PERIOD, end, len(plan)*1100+1)
    bus = ref.mean(t, (-d["vbus#branch"]-500e-6)*1e9, edges).reshape(len(plan), 1100)
    periods = []
    for j, (gap, label) in enumerate(plan):
        w = ref.section(d, ref.FIRST+j)
        a, _, _ = ref.trial(w, arm, j, clocks, gap, label)
        t0, flag = w["time"], w["flag"]
        assert max(a["rise1_us"], a["rise2_us"]) < a["fire_us"]
        assert a["fire_us"] < min(a["fall1_us"], a["fall2_us"])
        assert a["fires"] == a["releases"] == 1
        assert max(ref.window(t0, flag, -2., 0.)) < .1
        assert max(ref.window(t0, flag, 435.4, 435.8)) < .1
        window = ref.window(t0, flag, 39.5, 40.5)
        bit = int(np.interp(40, t0, flag) > .9)
        assert min((2*bit-1)*(window-.9)) > 0
        assert len(ref.crosses(t0, flag)) == len(ref.crosses(t0, flag, False)) == bit
        periods.append(dict(arm=arm, mask=mask, trial=j, gap_us=gap, label=label,
                            fire_us=a["fire_us"], flag=bit, private=a["ok"],
                            load_nJ=energy["load"][ref.FIRST+j],
                            bus_nJ=energy["bus"][ref.FIRST+j]))
    hist = {j: prefix(d, j) for j in (2, 7, 8, 9)}
    assert prep[-1]["fires"] == 1
    row = dict(arm=arm, mask=mask, seed=cfg.seed, prep=prefix(d, 0), points=len(t),
               low_V=d["local"].min(), high_V=d["local"].max(),
               isolated=sum(u["fires"] for u in prep[1:21]), reference_us=prep[-1]["first_us"],
               bias1_mV=prep[-1]["bias1_mV"], bias2_mV=prep[-1]["bias2_mV"])
    return row, periods, hist, bus


def compare(arm, a, b, site, data):
    _, pa, ha, va = data[a]
    _, pb, hb, vb = data[b]
    assert ha[site] == hb[site], (arm, a, b, site)
    assert np.array_equal(va[:site], vb[:site])
    assert [j for j, (x, y) in enumerate(zip(pa, pb, strict=True))
            if x["label"] != y["label"]] == ([] if b == 9 else [site])
    fire = np.array([1000*(x["fire_us"]-y["fire_us"])
                     for x, y in zip(pa, pb, strict=True)])
    delta = va-vb
    return dict(arm=arm, a=a, b=b, trial=site, prefix=ha[site],
                fire_ns=abs(fire[site]), later_ns=max(abs(fire[site+1:])),
                peak_nA=np.max(abs(delta[site])), now_nA=norm(delta[site]),
                later_nA=norm(delta[site+1:]), total_nA=norm(delta),
                final_nA=norm(delta[-1]))


def cube(arm, data):
    # Orthogonal decomposition over the eight settings. Subtract a common
    # reference before the transform to avoid subtracting large DC values.
    v = np.stack([data[m][3]-data[0][3] for m in range(8)])
    f = np.array([[x["fire_us"] for x in data[m][1]] for m in range(8)])*1000
    f -= f[:1].copy()
    rows = []
    for j in range(1, 8):
        signs = np.array([(-1)**((j & m).bit_count()) for m in range(8)])
        z = np.mean(v*signs[:, None, None], axis=0)
        g = np.mean(f*signs[:, None], axis=0)
        rows.append(dict(arm=arm, term=j, order=j.bit_count(), bus_nA=norm(z),
                         timing_ns=norm(g)))
    for values, key in ((v, "bus_nA"), (f, "timing_ns")):
        energy = np.var(values, axis=0).sum()
        assert math.isclose(sum(row[key]**2 for row in rows), energy, rel_tol=1e-9)
    return rows


def main(folder):
    cases, periods, swaps, effects = [], [], [], []
    for arm in SOURCES:
        data = {m: read(folder, arm, m) for m in masks(arm)}
        cases.extend(v[0] for v in data.values())
        periods.extend(x for v in data.values() for x in v[1])
        swaps.extend(compare(arm, *p, data) for p in pairs(arm))
        if arm in ("learn", "fixed"):
            effects.extend(cube(arm, data))
        print(arm, len(data), "runs")
    for filename, rows in zip(("cases.csv", "periods.csv", "swaps.csv", "effects.csv"),
                              (cases, periods, swaps, effects), strict=True):
        ref.write(folder, filename, rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(Path(sys.argv[1]))
