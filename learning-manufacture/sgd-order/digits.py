"""Enumerate a finite replay distribution on Digits. This only runs SGD forward."""

from collections import Counter
from itertools import product
from math import log2, fsum
import numpy as np
from sklearn.datasets import load_digits

from network import initialize, predict, train

N, WIDTH, EPOCHS, TAIL = 1536, 8, 8, 4
HIDDEN = (32, 16)
RATE = 0.1
SEEDS = range(5)
EPS = 1 / 256
CHUNK = 64


def entropy(values):
    counts = Counter(values)
    n = sum(counts.values())
    return log2(n) - fsum(f * log2(f) for f in counts.values()) / n


def robust_bound(probs, eps):
    """Lower bound on order information in a vector of perturbed top classes.

    Use a bitset for each possible forced class at a probe. No inference
    algorithm is used. The result is a count of pairwise incompatibilities.
    """
    n = len(probs)
    possible = [(1 << n) - 1] * n
    for col in probs.transpose(1, 0, 2):
        top_two = np.partition(col, -2, axis=1)[:, -2:]
        stable = top_two[:, 1] - top_two[:, 0] > 2 * eps
        winner = col.argmax(axis=1)
        classes = np.unique(winner[stable])
        if len(classes) <= 1:
            continue
        masks = {}
        for label in classes:
            compatible = ~stable | (winner == label)
            masks[label] = int.from_bytes(np.packbits(compatible, bitorder="little"), "little")
        for i in np.flatnonzero(stable):
            possible[i] &= masks[winner[i]]
    return log2(n) - fsum(log2(z.bit_count()) for z in possible) / n


def score_bound(scores, eps):
    """Same counting bound for simultaneous scalar scores, one per probe."""
    n = len(scores)
    neighbors = [(1 << n) - 1] * n
    for col in scores.T:
        if np.ptp(col) <= 2 * eps:
            continue
        indices = np.argsort(col).tolist()
        xs = col[indices].tolist()
        left = right = mask = 0
        for center, row in zip(xs, indices, strict=True):
            while right < n and xs[right] - center <= 2 * eps:
                mask |= 1 << indices[right]
                right += 1
            while center - xs[left] > 2 * eps:
                mask &= ~(1 << indices[left])
                left += 1
            neighbors[row] &= mask
    return log2(n) - fsum(log2(z.bit_count()) for z in neighbors) / n


def public_batches(epochs, removed, fixed):
    for epoch in epochs:
        if fixed:
            for g in epoch:
                block = g[g != removed]
                if len(block):
                    yield block
        else:
            ids = epoch[epoch != removed]
            for i in range(0, len(ids), WIDTH):
                yield ids[i:i+WIDTH]


def alternate(epochs, choices):
    """One representative per choice of the first row in each hidden batch."""
    copy = epochs.copy()
    for g, j in zip(copy[-1, -TAIL:], choices, strict=True):
        g[0], g[j] = g[j], g[0]
    return copy


def shortcuts(epochs, removed):
    # Every variant has the very same prefix until one slot before the suffix.
    yield from public_batches(epochs[:-1], removed, False)
    first = epochs[-1, :-TAIL]
    intact = first[first != removed]
    assert len(intact) % WIDTH == WIDTH - 1
    yield from intact[:-(WIDTH-1)].reshape(-1, WIDTH)


def varied_batches(epochs, removed, choices):
    first = epochs[-1, :-TAIL]
    carry = np.broadcast_to(first[first != removed][-(WIDTH-1):], (len(choices), WIDTH-1))
    for group, positions in zip(epochs[-1, -TAIL:], choices.T, strict=True):
        yield np.column_stack((carry, group[positions]))
        rest = np.arange(WIDTH)[None, :] != positions[:, None]
        carry = np.broadcast_to(group, rest.shape)[rest].reshape(-1, WIDTH-1)
    yield carry


def run(seed, images, targets):
    rng = np.random.default_rng(seed)
    ids = rng.permutation(len(images))
    records, held = ids[:N], ids[N:]
    epochs = np.stack([rng.permutation(records).reshape(-1, WIDTH) for _ in range(EPOCHS)])
    # The request is public and independent of all four hidden permutations.
    removed = epochs[-1, 0, 0]
    net = initialize(rng, (images.shape[1], *HIDDEN, 10))
    labels = np.eye(10)[targets]
    test, truth = images[held], targets[held]

    def replay(history, item, fixed):
        batches = public_batches(history, item, fixed)
        return train(net, images, labels, batches, RATE)

    def evaluate(model):
        return predict(model, test)

    def accuracy(model):
        return (evaluate(model).argmax(axis=-1) == truth).mean()

    original = replay(epochs, -1, True)
    pinned = replay(epochs, removed, True)
    prefix = train(net, images, labels, shortcuts(epochs, removed), RATE)
    grid = np.array(list(product(range(WIDTH), repeat=TAIL)))
    results = []
    for lo in range(0, len(grid), CHUNK):
        variation = varied_batches(epochs, removed, grid[lo:lo+CHUNK])
        results.append(evaluate(train(prefix, images, labels, variation, RATE)))
    probs = np.concatenate(results)
    assert np.isfinite(probs).all()
    # Full replay control without prefix reuse or the carry formula.
    errors = []
    for index in (0, 137, len(grid)//2, len(grid)-1):
        variant = alternate(epochs, grid[index])
        assert np.array_equal(np.sort(epochs, -1), np.sort(variant, -1))
        direct = list(public_batches(variant, removed, False))
        optimized = list(shortcuts(epochs, removed)) + [
            block[0] for block in varied_batches(epochs, removed, grid[index:index+1])]
        assert all(np.array_equal(np.sort(a), np.sort(b))
                   for a, b in zip(direct, optimized, strict=True))
        err = np.max(np.abs(evaluate(replay(variant, removed, False)) - probs[index]))
        assert err < 1e-10
        errors.append(err)
    other = alternate(epochs, grid[-1])
    for control, second in [(original, replay(other, -1, True)),
                            (pinned, replay(other, removed, True))]:
        for old, new in zip(control, second, strict=True):
            for a, b in zip(old, new, strict=True):
                assert np.array_equal(a, b)
    predicted = probs.argmax(axis=2)
    acc = (predicted == truth).mean(axis=1)
    signatures = list(map(bytes, predicted.astype(np.uint8)))
    ent = entropy(signatures)
    robust = robust_bound(probs, EPS)
    assert -1e-10 <= robust <= ent + 1e-10
    scores = probs[:, np.arange(len(held)), truth]
    bins = np.rint(128*scores).astype(np.int32)
    scalar = np.mean([entropy(col) for col in bins.T])
    score_ent = entropy(map(bytes, bins.astype(np.uint8)))
    conservative = score_bound(scores, EPS)
    assert -1e-10 <= conservative <= score_ent + 1e-10
    hard = np.mean([entropy(col) for col in predicted.T])
    return (accuracy(original), accuracy(pinned), acc.mean(), acc.min(), acc.max(),
            len(set(signatures)), ent, robust, scalar, hard, score_ent, conservative, max(errors))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    x, y = load_digits(return_X_y=True)
    assert len(np.unique(x, axis=0)) == len(x) == 1797
    print("seed original pinned compact_avg compact_min compact_max distinct "
          "vector_bits robust_bits rounded_bits_per_probe label_bits_per_probe score_vector_bits score_lower_bits max_diff")
    rows = []
    for seed in SEEDS:
        row = run(seed, x/16, y)
        rows.append(row)
        print(seed, *(f"{v:.6f}" for v in row[:-1]), f"{row[-1]:.3g}", flush=True)
    print("mean", *(f"{v:.6f}" for v in np.mean(rows, axis=0)[:-1]))
