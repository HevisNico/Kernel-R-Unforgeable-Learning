"""Follow-up. Exhaust all choices at one boundary per recall seed."""
import argparse
import csv
from pathlib import Path

import causal as net
import numpy as np


def trial(seed, path):
    with np.load(path / f"seq_{seed}.npz") as f:
        plan, seq, truth = f["plan"], f["seq"], f["truth"]
        gone, A, M = int(f["gone"]), f["A"], f["M"]
        ids = f["test_ids"]

    # Reconstruct the starting weights. Check the original plan before using it.
    rng = np.random.default_rng(50100 + seed)
    prefix = rng.permutation(np.indices([net.VOCAB] * net.LENGTH)
                             .reshape(net.LENGTH, -1).T)[:net.N + net.TEST]
    np.testing.assert_array_equal(prefix, seq[:, :-1])
    drawn = np.stack([rng.permutation(net.N) for _ in range(net.EPOCHS)])
    np.testing.assert_array_equal(plan, drawn.reshape(plan.shape))
    w = net.initialize(rng)
    positions = np.argmax((plan == gone).any(-1), axis=-1)
    epoch = int(np.flatnonzero(positions < plan.shape[1] - 1)[0])
    j = int(positions[epoch] + 1)
    versions = np.repeat(plan[None], net.BATCH, axis=0)
    for k in range(net.BATCH):
        block = versions[k, epoch, j]
        block[0], block[k] = block[k], block[0]
    np.testing.assert_array_equal(versions[:, epoch, j, 0], plan[epoch, j])
    assert np.all(np.sort(versions, axis=-1) == np.sort(plan, axis=-1))
    orders = versions.reshape(net.BATCH, net.EPOCHS, net.N)
    replay = net.compact(orders, gone)

    # Every alternative differs from variant zero at precisely two adjacent steps.
    idx = epoch * plan.shape[1] + j
    for i, batch in enumerate(net.batches(replay)):
        changed = np.any(batch[1:] != batch[:1], axis=1)
        assert np.all(changed == (i in [idx - 1, idx]))
    probe = seq[None, net.N:]

    def predict(streams, **kw):
        fit, _ = net.train(w, seq, streams, **kw)
        inputs = np.broadcast_to(probe, (len(streams), *probe.shape[1:]))
        return net.model(fit, inputs)[:, :, -1, :]

    for mask, ref in [(-1, A), (gone, M)]:
        check = predict(orders, mask=mask)
        np.testing.assert_allclose(check, np.broadcast_to(ref, check.shape),
                                   rtol=0, atol=1e-12)

    C, D = predict(replay), predict(replay, nominal=True)
    assert np.isfinite(C).all() and np.isfinite(D).all()
    a, m, c, d = (p[..., np.arange(net.TEST), truth] for p in (A, M, C, D))

    def both(delta, eps=.01):
        return (delta.min(0) <= -eps) & (delta.max(0) >= eps)

    passed = both(c - a)
    row = dict(seed=seed, gone=gone, epoch=epoch, group=j,
               probes=net.TEST, CA1=passed.sum(), CA5=both(c-a, .05).sum(),
               CM1=both(c-m).sum(), DA1=both(d-a).sum(), DM1=both(d-m).sum(),
               different_winners=(np.ptp(C.argmax(-1), axis=0) > 0).sum(),
               max_span_pp=100*np.ptp(c, axis=0).max())
    example = []
    if passed.any():
        i = int(np.flatnonzero(passed)[0])
        for k in range(net.BATCH):
            example.append(dict(seed=seed, index=i, test_id=ids[i], truth=truth[i],
                                choice=k, moved=plan[epoch, j, k], A=a[i], M=m[i],
                                C=c[k, i], D=d[k, i], winner=C[k, i].argmax()))
    return row, example


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    rows, examples = [], []
    for seed in range(6, 26):
        row, witness = trial(seed, args.raw)
        rows.append(row)
        examples.extend(witness)
    for name, table in [("boundary", rows), ("boundary_examples", examples)]:
        if table:
            with (args.out / f"{name}.csv").open("w", newline="") as out:
                writer = csv.DictWriter(out, table[0].keys(), lineterminator="\n")
                writer.writeheader()
                writer.writerows(table)
    print("Checks passed for all 20 seeds. Counts over 2560 probe-seed pairs")
    for key in ["CA1", "CM1", "DA1", "DM1", "CA5", "different_winners"]:
        print(key, sum(r[key] for r in rows), "in",
              sum(r[key] > 0 for r in rows), "seeds")


if __name__ == "__main__":
    main()
