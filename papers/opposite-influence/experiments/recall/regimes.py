"""An exhaustive single-boundary rate comparison on the recall decoder."""
import argparse
import csv
from pathlib import Path

import causal as net
import numpy as np

PEAKS = (.003, .006, .009, .012, .015)
MARGIN = .01


def run(seed, out):
    rng = np.random.default_rng(50100 + seed)
    x = rng.permutation(np.indices([net.VOCAB] * net.LENGTH)
                        .reshape(net.LENGTH, -1).T)[:net.N + net.TEST]
    y = np.where(x[:, -1] < 3, x[:, 0], x[:, 1])
    seq = np.column_stack([x, y])
    plan = np.stack([rng.permutation(net.N) for _ in range(net.EPOCHS)])
    start = net.initialize(rng)
    gone = int(np.random.default_rng(71100 + seed).integers(net.N))
    versions = np.repeat(plan[None], net.BATCH, axis=0)
    # First group after the deletion group in the earliest eligible epoch.
    cut = np.argmax(plan == gone, axis=-1) // net.BATCH
    epoch = int(np.flatnonzero(cut < net.N // net.BATCH - 1)[0])
    offset = int((cut[epoch] + 1) * net.BATCH)
    for k in range(net.BATCH):
        block = versions[k, epoch, offset:offset + net.BATCH]
        block[0], block[k] = block[k], block[0]
    for ids in net.batches(versions):
        assert np.all(ids == ids[:1])
    replay = net.compact(versions, gone)
    idx = (epoch * net.N + offset) // net.BATCH
    for i, ids in enumerate(net.batches(replay)):
        assert np.all(np.any(ids[1:] != ids[:1], axis=1) == (i in [idx - 1, idx]))

    def predict(streams):
        fit, _ = net.train(start, seq, streams)
        probe = np.broadcast_to(seq[None, net.N:], (len(streams), net.TEST, net.LENGTH+1))
        probs = net.model(fit, probe)[:, :, -1, :]
        assert np.isfinite(probs).all()
        return probs[:, np.arange(net.TEST), y[net.N:]], probs.argmax(-1)

    # Changing a schedule changes the factual trajectory. Compare orders only
    # within each schedule, with the same deterministic plan and start.
    summary = []
    original = net.LR
    try:
        for peak in PEAKS:
            net.LR = peak * (.05 + .95 * (1 + np.cos(np.linspace(0, np.pi, net.STEPS))) / 2)
            if peak == net.MAX_LR:
                np.testing.assert_array_equal(net.LR, original)
            a, winner = predict(versions)
            assert np.all(a == a[:1])
            c, _ = predict(replay)
            delta = c - a
            low, high = delta.min(0), delta.max(0)
            pos, neg = low >= MARGIN, high <= -MARGIN
            both = (low <= -MARGIN) & (high >= MARGIN)
            codes = np.select([pos, neg, both], ["positive", "negative", "both"], default="other")
            summary.append(dict(seed=seed, peak=peak, accuracy=(winner == y[net.N:]).mean(),
                                positive=pos.sum(), negative=neg.sum(), both=both.sum(),
                                other=(codes == "other").sum()))
            for i in range(net.TEST):
                out.writerow([seed, peak, i, gone, epoch, offset//net.BATCH, y[net.N+i],
                              a[0, i], low[i], high[i], codes[i]])
    finally:
        net.LR = original
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--tables", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    rows = []
    for seed in range(6, 26):
        with (args.out / f"rates_{seed}.csv").open("w", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["seed", "peak", "index", "gone", "epoch", "group", "target",
                             "A", "lower", "upper", "classification"])
            rows.extend(run(seed, writer))
    args.tables.mkdir(exist_ok=True, parents=True)
    with (args.tables / "rates.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    # Same example as witness.py, selected before varying the schedule.
    with (args.out / "rates_9.csv").open() as source, (
        args.tables / "rate_witness.csv"
    ).open("w", newline="") as out:
        reader = csv.DictReader(source)
        writer = csv.DictWriter(out, reader.fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(r for r in reader if int(r["index"]) == 32)
    for peak in PEAKS:
        chosen = [r for r in rows if r["peak"] == peak]
        totals = [sum(int(r[k]) for r in chosen) for k in ("positive", "negative", "both", "other")]
        assert sum(totals) == 20 * net.TEST
        if peak == net.MAX_LR:
            assert totals[2] == 211
        print(peak, np.mean([r["accuracy"] for r in chosen]), *totals)


if __name__ == "__main__":
    main()
