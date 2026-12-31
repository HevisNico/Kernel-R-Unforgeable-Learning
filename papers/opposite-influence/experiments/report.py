"""Summarize matched replays. All thresholds are applied before rounding."""
import argparse
import csv
from pathlib import Path

import numpy as np

# File prefix, first seed, probes, number of classes.
TASKS = {"digits": ("vision", 5, 261, 10), "recall": ("seq", 6, 128, 6),
         "characters": ("text", 30, 128, 27), "finetune": ("warm", 50, 128, 27),
         "recall32": ("single", 6, 128, 6)}
R, REQUIRED = 64, 7


def save(path, rows):
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, list(rows[0]), lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({k: format(v, ".12g") if isinstance(v, (float, np.floating))
                             else v for k, v in row.items()})


def analyze(task, seed, data):
    _, _, n, classes = TASKS[task]
    t, ids = data["truth"], data["test_ids"]
    assert int(data["seed"]) == seed and len(set(ids)) == len(t) == n
    assert np.all((0 <= t) & (t < classes))
    row = dict(task=task, seed=seed, gone=int(data["gone"]), probes=n)
    scores, winners = {}, {}
    for key in "AMCD":
        p = data[key]
        expected = (n, classes) if key in "AM" else (R, n, classes)
        assert p.shape == expected and np.isfinite(p).all() and p.min() >= 0
        np.testing.assert_allclose(p.sum(-1), 1, atol=1e-6 if task == "recall32" else 1e-13, rtol=0)
        scores[key] = p[..., np.arange(n), t].astype(float)
        winners[key] = p.argmax(-1)
        row["accuracy_" + key] = (winners[key] == t).mean()
        row["nll_" + key] = -np.log(scores[key]).mean()
    if "unigram" in data:
        u = data["unigram"]
        row["accuracy_unigram"] = (u.argmax() == t).mean()
        row["nll_unigram"] = -np.log(u[t]).mean()
    else:
        row["accuracy_unigram"] = row["nll_unigram"] = ""

    if "before" in data:
        pre = data["before"]
        row["accuracy_before"] = (pre.argmax(-1) == t).mean()
        row["nll_before"] = -np.log(pre[np.arange(n), t]).mean()
    else:
        row["accuracy_before"] = row["nll_before"] = ""
    a, m, c, d = (scores[x] for x in "AMCD")
    assert np.allclose(c-a, (c-m)+(m-a), rtol=0, atol=1e-15)
    cols = dict(seed=np.full(n, seed), index=np.arange(n), test_id=ids, target=t, A=a, M=m)
    row["eligible1"] = ((.01 <= a) & (a <= .99)).sum()
    row["mask1"] = (abs(m-a) >= .01).sum()
    row["mask5"] = (abs(m-a) >= .05).sum()
    passed = {}
    for key in ["CA", "CM", "DA", "DM"]:
        delta = scores[key[0]] - scores[key[1]]
        row["mae_" + key] = np.abs(delta).mean()
        for pp in [1, 5]:
            tag = key + str(pp)
            hi = (delta >= pp / 100).sum(0)
            lo = (delta <= -pp / 100).sum(0)
            cols[tag + "_lo"], cols[tag + "_hi"] = lo, hi
            passed[tag] = (lo >= REQUIRED) & (hi >= REQUIRED)
            row[tag] = passed[tag].sum()
            if key == "CA" and pp == 1:
                row["any_CA1"] = ((lo > 0) & (hi > 0)).sum()
                row["opposite_pair"] = (2 * lo * hi / (R * (R - 1))).mean()
    row["mae_MA"], row["mae_CD"] = np.abs(m-a).mean(), np.abs(c-d).mean()
    row["also_CM1"] = (passed["CA1"] & passed["CM1"]).sum()
    row["also_DA1"] = (passed["CA1"] & passed["DA1"]).sum()

    for key in "CD":
        counts = np.stack([(winners[key] == i).sum(0) for i in range(classes)])
        assert np.all(counts.sum(0) == R)
        second = np.sort(counts, axis=0)[-2]
        cols[key + "_second"] = second
        row["two_" + key] = (second >= REQUIRED).sum()
        if key == "C":
            same = (winners[key] == winners["A"]).all(0)
            cols["C_keeps_A"] = same.astype(int)
            row["CA1_keeps_A"] = (passed["CA1"] & same).sum()
            row["CA1_two_C"] = (passed["CA1"] & (second >= REQUIRED)).sum()
            pairs = R*(R-1) - (counts*(counts-1)).sum(0)
            cols["C_disagree_pairs"] = pairs
            row["different_pair"] = (pairs / (R*(R-1))).mean()
    probes = [dict(zip(cols, values)) for values in zip(*cols.values(), strict=True)]
    examples = []
    if passed["CA1"].any():
        j = int(np.flatnonzero(passed["CA1"])[0])
        for r in range(R):
            examples.append(dict(task=task, seed=seed, gone=row["gone"], index=j,
                                 test_id=ids[j], target=t[j], draw=r, A=a[j], M=m[j],
                                 C=c[r, j], D=d[r, j], top_A=winners["A"][j],
                                 top_C=winners["C"][r, j], top_D=winners["D"][r, j]))
    return row, probes, examples


def summarize(task, rows):
    def col(k):
        return np.array([r[k] for r in rows])

    n = col("probes")
    counts = col("CA1")
    rates = counts / n
    # Resample whole seed rows, preserving the pairing of the two divisors.
    rng = np.random.default_rng(26591)
    boot = rng.integers(len(n), size=(20000, len(n)))

    def interval(x):
        return np.quantile(x[boot].mean(1), [.025, .975])

    lo, hi = interval(rates)
    delta = (counts - col("DA1")) / n
    dlo, dhi = interval(delta)
    result = dict(task=task, seeds=len(rows), probes=n.sum(), seeds_passing=(counts > 0).sum(),
                  rate=rates.mean(), median=np.median(rates), minimum=rates.min(),
                  maximum=rates.max(), seed_lo=lo, seed_hi=hi,
                  rate_minus_D=delta.mean(), paired_lo=dlo, paired_hi=dhi)
    for k in rows[0]:
        if k in ["task", "seed", "gone", "probes"]:
            continue
        if isinstance(rows[0][k], str):
            result[k] = ""
        elif k.startswith(("accuracy_", "nll_", "mae_")) or k.endswith("_pair"):
            result[k] = col(k).mean()
        else:
            result[k] = col(k).sum()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path, default=Path("raw"))
    parser.add_argument("--out", type=Path, default=Path("results"))
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    seeds, summary, examples = [], [], []
    recall = {}
    for task, (prefix, start, _, _) in TASKS.items():
        rows, probes = [], []
        for seed in range(start, start + 20):
            with np.load(args.raw / f"{prefix}_{seed}.npz") as f:
                record, tests, witness = analyze(task, seed, f)
                rows.append(record)
                probes.extend(tests)
                examples.extend(witness)
        if task in ("recall", "recall32"):
            recall[task] = {(r["seed"], r["test_id"]) for r in probes
                            if min(r["CA1_lo"], r["CA1_hi"]) >= REQUIRED}
        save(args.out / f"{task}.csv", probes)
        summary.append(summarize(task, rows))
        seeds.extend(rows)
        print(task, summary[-1]["CA1"], "of", summary[-1]["probes"])
    print("Recall CA1 overlap across precisions", len(recall["recall"] & recall["recall32"]))
    save(args.out / "seeds.csv", seeds)
    save(args.out / "summary.csv", summary)
    save(args.out / "examples.csv", examples)


if __name__ == "__main__":
    main()
