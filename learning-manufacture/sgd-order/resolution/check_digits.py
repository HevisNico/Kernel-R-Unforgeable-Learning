"""Forward replay on a public finite distribution at two training precisions."""

from itertools import product
from pathlib import Path
import sys

import numpy as np
from sklearn.datasets import load_digits

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import digits as d
from network import initialize, predict, train


GRID = np.array(list(product(range(d.WIDTH), repeat=d.TAIL)))
SIZE = len(GRID)


def experiment(seed, dtype, images, targets):
    """Reuse the split, SGD equations and 12-bit distribution in digits.py."""
    rng = np.random.default_rng(seed)
    ids = rng.permutation(len(images))
    records, held = ids[:d.N], ids[d.N:]
    epochs = np.stack([rng.permutation(records).reshape(-1, d.WIDTH)
                       for _ in range(d.EPOCHS)])
    removed = epochs[-1, 0, 0]
    net = [(w.astype(dtype), b.astype(dtype))
           for w, b in initialize(rng, (64, *d.HIDDEN, 10))]
    x = images.astype(dtype)
    y = np.eye(10, dtype=dtype)[targets]
    test = x[held]
    truth = targets[held]
    prefix = train(net, x, y, d.shortcuts(epochs, removed), d.RATE)
    assert all(v.dtype == dtype for layer in prefix for v in layer)
    scores = np.empty((SIZE, len(test), 10), dtype=dtype)
    for lo in range(0, SIZE, d.CHUNK):
        batch = GRID[lo:lo+d.CHUNK]
        blocks = d.varied_batches(epochs, removed, batch)
        model = train(prefix, x, y, blocks, d.RATE)
        probs = predict(model, test)
        assert probs.dtype == dtype and np.all((0 < probs) & (probs <= 1))
        scores[lo:lo+len(batch)] = probs

    def full(history, item, pinned):
        steps = d.public_batches(history, item, pinned)
        return train(net, x, y, steps, d.RATE)

    # Rebuild from flat streams, without the prefix optimization.
    for item in (-1, removed):
        left = full(epochs, item, True)
        right = full(d.alternate(epochs, GRID[-1]), item, True)
        assert all(np.array_equal(a, b) for old, new in zip(left, right, strict=True)
                   for a, b in zip(old, new, strict=True))
    direct_diff = 0.0
    for i in (0, 137, SIZE//2, SIZE-1):
        variant = d.alternate(epochs, GRID[i])
        direct = predict(full(variant, removed, False), test)
        direct_diff = max(direct_diff, float(np.max(np.abs(direct-scores[i]))))
    assert direct_diff <= (1e-5 if dtype == np.float32 else 1e-10)
    return scores, truth, direct_diff


def summarize(rows):
    """Entropy, exact distinct count and uniqueness for equiprobable rows."""
    flat = np.ascontiguousarray(rows.reshape(len(rows), -1))
    keys = flat.view(np.dtype((np.void, flat.shape[1]*flat.itemsize))).ravel()
    counts = np.unique(keys, return_counts=True)[1]
    bits = np.log2(len(rows))-np.dot(counts, np.log2(counts))/len(rows)
    return bits, int(len(counts) == len(rows))


def minimum_distance(a, b, bound):
    """Minimum across different profiles, capped at bound, in binary32 ranks.

    Pool two implementations, each with rows in the same profile order.
    Positive finite binary32 values are ordered by their unsigned bit patterns.
    A pair below the bound must be close in the widest coordinate too.
    All comparisons after the casts are exact integer operations.
    """
    if bound == 0:
        return 0
    assert a.shape == b.shape and np.all(a > 0) and np.all(b > 0)
    codes = np.concatenate((a, b)).astype(np.float32).view(np.uint32).astype(np.int64)
    axis = np.argmax(np.ptp(codes, axis=0))
    order = np.argsort(codes[:, axis])
    xs = codes[order, axis]
    ends = np.searchsorted(xs, xs+bound, side="left")
    # Chunk the sweep to bound storage when a coordinate has many ties.
    for offset in range(0, len(xs), 256):
        positions = np.arange(offset, min(offset+256, len(xs)))
        counts = ends[positions]-positions-1
        left = np.repeat(positions, counts)
        right = left+1+np.arange(len(left))-np.repeat(np.cumsum(counts)-counts, counts)
        i, j = order[left], order[right]
        keep = (i % len(a)) != (j % len(a))
        if keep.any():
            distances = np.max(np.abs(codes[i[keep]]-codes[j[keep]]), axis=1)
            bound = min(bound, int(distances.min()))
    return bound


def check_distance():
    rng = np.random.default_rng(42)
    same = np.ones((3, 10), dtype=np.float32)
    assert minimum_distance(same, same, 65) == minimum_distance(same, same, 0) == 0
    for size in (2, 15, 137):
        for bound in (4, 97, 500):
            z = rng.integers(10**8, 10**8+100, (2*size, 4), dtype=np.uint32)
            x, y = np.split(z.view(np.float32), 2)
            v = z.astype(np.int64)
            dist = np.max(np.abs(v[:, None]-v[None]), axis=2)
            valid = np.arange(2*size) % size
            brute = dist[valid[:, None] != valid[None]].min()
            assert minimum_distance(x, y, bound) == min(bound, brute)


def run(seed, images, targets):
    z, truth, err = experiment(seed, np.float32, images, targets)
    w, other, err64 = experiment(seed, np.float64, images, targets)
    assert np.array_equal(truth, other)
    rows = []
    minimum = 65
    for a, b, y in zip(z.transpose(1, 0, 2), w.transpose(1, 0, 2), truth, strict=True):
        minimum = minimum_distance(a, b, minimum)
        rows.append((*summarize(a[:, 0]), *summarize(b[:, 0]),
                     summarize(a[:, y])[0], summarize(a.argmax(axis=1))[0],
                     *summarize(a.astype(np.float16)), summarize(a)[1]))
    data = np.array(rows)
    accuracy = np.mean(z.argmax(axis=-1) == truth)
    return (len(truth), accuracy, data[:, 0].mean(), data[:, 1].sum(),
            data[:, 2].mean(), data[:, 3].sum(), data[:, 4].mean(),
            data[:, 5].mean(), data[:, 6].mean(), data[:, 7].sum(),
            data[:, 8].sum(), minimum, err, err64)


def main():
    check_distance()
    x, y = load_digits(return_X_y=True)
    assert len(x) == 1797 and SIZE == 4096
    print("seed images accuracy32 class0_H32 class0_full32 class0_H64 class0_full64 "
          "truth_H32 label_H32 vector_H16 vector_full16 vector_full32 "
          "pooled_rank_gap_cap65 direct32 direct64")
    rows = []
    for seed in d.SEEDS:
        row = run(seed, x/16, y)
        rows.append(row)
        print(seed, *(f"{v:.7f}" if i in (1, 2, 4, 6, 7, 8) else f"{v:g}"
                      for i, v in enumerate(row)), flush=True)
    print("means", *(f"{v:.7f}" for v in np.mean(rows, axis=0)[[1, 2, 4, 6, 7, 8]]))
    print("counts", *(int(v) for v in np.sum(rows, axis=0)[[0, 3, 5, 9, 10]]))
    print("min_pooled_rank_gap_cap65", min(row[11] for row in rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
