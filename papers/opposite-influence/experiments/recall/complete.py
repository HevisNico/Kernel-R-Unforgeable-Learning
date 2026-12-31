"""One pass of AdamW. Enumerate every replay allowed by the batch sets."""
import argparse
import csv
from itertools import product
from pathlib import Path

import causal as net
import numpy as np


RATES = (.006, .012)
B = net.BATCH


def setup(seed):
    # Recreate the data, first epoch and initialization of the main recall run.
    rng = np.random.default_rng(50100 + seed)
    x = rng.permutation(np.indices([net.VOCAB] * net.LENGTH)
                        .reshape(net.LENGTH, -1).T)[:net.N + net.TEST]
    y = np.where(x[:, -1] < net.VOCAB // 2, x[:, 0], x[:, 1])
    seq = np.column_stack([x, y])
    plans = [rng.permutation(net.N) for _ in range(net.EPOCHS)]
    start = net.initialize(rng)
    plan = plans[0].reshape(-1, B)
    # This request depends only on the visible sets.
    gone = int(plan[-3].min())
    versions = np.repeat(plan[None], B**2, axis=0)
    for stream, (j, k) in zip(versions, product(range(B), repeat=2)):
        for group, h in ((stream[-2], j), (stream[-1], k)):
            group[0], group[h] = group[h], group[0]
    assert np.all(np.sort(versions, -1) == np.sort(plan, -1))
    orders = versions.reshape(B**2, 1, net.N)
    replay = orders[orders != gone].reshape(B**2, 1, net.N - 1)
    groups = list(net.batches(replay))
    assert np.unique(np.concatenate(groups, axis=1), axis=0).shape[0] == B**2
    assert all(np.all(g == g[:1]) for g in groups[:-3])
    return seq, start, gone, orders, replay


def score(start, seq, streams):
    fit, _ = net.train(start, seq, streams)
    probe = np.broadcast_to(seq[None, net.N:], (len(streams), net.TEST, net.LENGTH+1))
    probs = net.model(fit, probe)[:, :, -1, :]
    assert np.isfinite(probs).all()
    y = seq[net.N:, -1]
    return probs[:, np.arange(net.TEST), y], probs.argmax(-1) == y


def run(seed, out):
    seq, start, gone, orders, replay = setup(seed)
    old = net.STEPS, net.LR
    results = []
    try:
        net.STEPS = net.N // B
        for rate in RATES:
            net.LR = np.full(net.STEPS, rate)
            # All factual updates see identical sorted arrays.
            assert all(np.all(g == g[:1]) for g in net.batches(orders))
            a, correct = score(start, seq, orders[:1])
            c, _ = score(start, seq, replay)
            lo, hi = (c-a).min(0), (c-a).max(0)
            assert np.all((lo != 0) & (hi != 0))  # No endpoint ties in these runs.
            np.savez(out / f"complete_{seed}_{rate}.npz", original=orders[0],
                     gone=gone, first=orders[:, 0, [-2*B, -B]], A=a[0], C=c)
            results.append((a[0], lo, hi, correct[0]))
    finally:
        net.STEPS, net.LR = old
    return gone, np.asarray(results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--tables", type=Path, required=True)
    args = parser.parse_args()
    for path in (args.out, args.tables):
        path.mkdir(exist_ok=True, parents=True)
    rows, witnesses = [], []
    for seed in range(6, 26):
        gone, result = run(seed, args.out)
        a, lo, hi, correct = result.transpose(1, 0, 2)
        fixed = np.maximum(lo, -hi)   # positive iff sign is identified
        mixed = np.minimum(-lo, hi)  # positive iff both strict signs occur
        for i, rate in enumerate(RATES):
            for margin in (0., .001, .01):
                pos, neg, both = lo[i] >= margin, hi[i] <= -margin, mixed[i] >= margin
                other = ~(pos | neg | both)
                rows.append(dict(seed=seed, gone=gone, rate=rate, margin=margin,
                                 accuracy=correct[i].mean(), positive=pos.sum(),
                                 negative=neg.sum(), both=both.sum(), other=other.sum(),
                                 fixed_to_both=((fixed[i] >= margin) &
                                                (mixed[1-i] >= margin)).sum()))
            # The table reports both directions. The example uses the forward one.
        for j in np.flatnonzero((fixed[0] > 0) & (mixed[1] > 0)):
            witnesses.append(dict(seed=seed, gone=gone, index=j, A006=a[0, j],
                                  low006=lo[0, j], high006=hi[0, j], A012=a[1, j],
                                  low012=lo[1, j], high012=hi[1, j],
                                  margin=min(fixed[0, j], mixed[1, j])))
    best = max(witnesses, key=lambda x: x["margin"])
    for filename, records in (("complete.csv", rows), ("complete_witness.csv", [best])):
        with (args.tables / filename).open("w", newline="") as out:
            writer = csv.DictWriter(out, records[0].keys(), lineterminator="\n")
            writer.writeheader()
            writer.writerows(records)
    for rate in RATES:
        for margin in (0., .001, .01):
            cases = [r for r in rows if r["rate"] == rate and r["margin"] == margin]
            totals = [sum(r[k] for r in cases) for k in
                      ("positive", "negative", "both", "other", "fixed_to_both")]
            assert sum(totals[:4]) == 20 * net.TEST
            print(rate, margin, np.mean([r["accuracy"] for r in cases]), *totals)
    print(best)


if __name__ == "__main__":
    main()
