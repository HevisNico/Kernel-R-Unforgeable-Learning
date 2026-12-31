"""Exploratory character experiment with a disjoint pretraining set.

Run beside characters.py with --root pointing at a checkout of the base
revision. Each request applies only to the single fine-tuning epoch.
"""
import argparse
import time
from pathlib import Path

import characters as core
import numpy as np

PRE, PRE_EPOCHS, N = 1792, 5, 256
BATCH, TEST, DRAWS = core.BATCH, core.TEST, core.DRAWS
PRE_STEPS = PRE // BATCH * PRE_EPOCHS
PRE_RATES = 0.006 * (0.1 + 0.9 * (1 + np.cos(np.linspace(0, np.pi, PRE_STEPS))) / 2)
FINE_RATES = np.full(N // BATCH, 0.001)


def update(w, m, v, gradients, step, rate):
    """Bias-corrected AdamW with the rate supplied by the current phase."""
    m = [0.9 * u + 0.1 * d for u, d in zip(m, gradients)]
    v = [0.999 * u + 0.001 * d * d for u, d in zip(v, gradients)]
    w = [(1 - rate * core.DECAY) * x - rate * (u / (1 - 0.9**step))
         / (np.sqrt(z / (1 - 0.999**step)) + 1e-8) for x, u, z in zip(w, m, v)]
    return w, m, v


def train(net, data, ids, rates, mask=-1, nominal=False, record=False):
    """Every call starts a new optimizer, including the fine-tuning calls."""
    w = [np.repeat(x, len(ids), axis=0) for x in net]
    m = [np.zeros_like(x) for x in w]
    v = [np.zeros_like(x) for x in w]
    trace = []
    for step, (rows, rate) in enumerate(zip(core.batches(ids), rates, strict=True), 1):
        _, g = core.model(w, data[rows], rows != mask, BATCH if nominal else None)
        w, m, v = update(w, m, v, g, step, rate)
        if record:
            trace.append(np.concatenate([a.ravel() for a in w + m + v + g]))
    if not all(np.isfinite(a).all() for a in w + m + v):
        raise ValueError("Nonfinite optimizer state")
    return w, trace


def checks():
    core.checks()
    # Check the schedule-independent update against the scalar-tested one.
    w = core.initialize(np.random.default_rng(1203))
    zero = [np.zeros_like(x) for x in w]
    state = w, zero, zero
    for i, scale in enumerate((0.2, 0.0, -0.5), 1):
        grad = [scale * x for x in w]
        ref = core.adamw(*state, grad, i)
        state = update(*state, grad, i, core.LR[i - 1])
        for a, b in zip(sum(state, []), sum(ref, []), strict=True):
            np.testing.assert_array_equal(a, b)


def compact(orders, gone):
    np.testing.assert_array_equal((orders == gone).sum(-1), 1)
    return orders[orders != gone].reshape(len(orders), 1, N - 1)


def trial(seed, out, rows):
    rng = np.random.default_rng(50100 + seed)
    sample = rng.permutation(rows)[:PRE + N + TEST]
    prefix_ids = np.ravel_multi_index(sample[:, :core.LENGTH].T, (core.VOCAB,) * core.LENGTH)
    if len(np.unique(prefix_ids)) != PRE + N + TEST:
        raise ValueError("Pretraining, fine-tuning and test prefixes must be disjoint")
    pre, seq = sample[:PRE], sample[PRE:]
    counts = np.bincount(sample[:PRE + N, 1:].ravel(), minlength=core.VOCAB)
    unigram = (counts + 1) / (counts.sum() + core.VOCAB)
    pre_ids = np.stack([rng.permutation(PRE) for _ in range(PRE_EPOCHS)])[None]
    net, _ = train(core.initialize(rng), pre, pre_ids, PRE_RATES)
    plan = rng.permutation(N).reshape(1, -1, BATCH)
    gone = int(np.random.default_rng(71100 + seed).integers(N))
    scopes = np.random.default_rng(81200 + seed).permuted(
        np.broadcast_to(plan, (DRAWS, *plan.shape)), axis=-1)
    np.testing.assert_array_equal(np.sort(scopes, -1), np.broadcast_to(np.sort(plan, -1), scopes.shape))
    original = plan.reshape(1, 1, N)
    orders = scopes.reshape(DRAWS, 1, N)
    replay = compact(orders, gone)
    probe = seq[None, N:]

    def score(w):
        data = np.broadcast_to(probe, (len(w[0]), TEST, core.LENGTH + 1))
        p = core.model(w, data)[:, :, -1, :]
        if not np.isfinite(p).all():
            raise ValueError("Nonfinite predictions")
        np.testing.assert_allclose(p.sum(-1), 1, rtol=0, atol=1e-14)
        return p

    before = score(net)[0]
    base = []
    for mask in [-1, gone]:
        fit, trace = train(net, seq, original, FINE_RATES, mask, record=True)
        _, other = train(net, seq, orders[:1], FINE_RATES, mask, record=True)
        core.equal_trace(trace, other)
        base.append(score(fit)[0])

    # The deletion group itself has no earlier open slot. When there are no
    # preceding groups, reversing it preserves the canonical replay inputs.
    control = scopes[0].copy()
    boundary = np.nonzero(control[0] == gone)[0].item()
    stop = max(boundary, 1)
    control[0, :stop] = control[0, :stop, ::-1]
    if np.array_equal(control, scopes[0]):
        raise ValueError("Negative control changed no rows")
    prior = compact(control.reshape(1, 1, N), gone)
    for x, y in zip(core.batches(prior), core.batches(replay[:1]), strict=True):
        np.testing.assert_array_equal(x, y)

    outputs = []
    for nominal in [False, True]:
        ref, trace = train(net, seq, replay[:1], FINE_RATES, nominal=nominal, record=True)
        _, other = train(net, seq, prior, FINE_RATES, nominal=nominal, record=True)
        core.equal_trace(trace, other)
        scores = []
        for i in range(0, DRAWS, 16):
            fit, _ = train(net, seq, replay[i:i + 16], FINE_RATES, nominal=nominal)
            scores.append(score(fit))
        scores = np.concatenate(scores)
        np.testing.assert_allclose(scores[:1], score(ref), atol=1e-10, rtol=0)
        outputs.append(scores)

    np.savez_compressed(out / f"warm_{seed}.npz", seed=seed, seq=seq, plan=plan, gone=gone,
                        A=base[0], M=base[1], C=outputs[0], D=outputs[1],
                        truth=seq[N:, -1], unigram=unigram, test_ids=prefix_ids[PRE + N:],
                        orders=orders, before=before, pre=pre, pre_ids=pre_ids)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("warm_raw"))
    parser.add_argument("--seeds", type=int, nargs="+", default=list(range(50, 70)))
    parser.add_argument("--root", type=Path, required=True, help="Repository root at the base revision")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    print("NumPy", np.__version__, "float64")
    checks()
    rows = core.catalogue(args.root)
    start = time.monotonic()
    for seed in args.seeds:
        trial(seed, args.out, rows)
        print(f"Seed {seed} passed. Elapsed {time.monotonic() - start:.1f} seconds", flush=True)


if __name__ == "__main__":
    main()
