"""Digits experiment. Run with Python 3 and single-threaded NumPy."""
import argparse
import os
from pathlib import Path
from time import perf_counter

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from sklearn.datasets import load_digits

from vit import init, model, step, fresh
from checks import check

N, E, B, DRAWS = 1536, 8, 8, 64
RATES = .003 * (1 + np.cos(np.linspace(0, np.pi, E * (N // B)))) / 2


def compact(streams, gone):
    """Stable deletion, separately by stream and epoch. Do not sort yet."""
    r, e = streams.shape[:2]
    assert np.all((streams == gone).sum(axis=(-1, -2)) == 1)
    return streams[streams != gone].reshape(r, e, N - 1)


def batches(streams):
    """Only now do we sort by ID to fix the arithmetic of each batch."""
    for epoch in streams.transpose(1, 0, 2):
        for start in range(0, epoch.shape[1], B):
            yield np.sort(epoch[:, start:start+B], axis=-1)


def check_controls(plan, draws, gone):
    # The canonical factual and masked inputs match at every step for all draws.
    assert np.all(np.sort(draws, -1) == np.sort(plan, -1))
    # Reverse only strictly earlier batches. No replay input should change.
    before = np.argmax((plan == gone).any(axis=-1), axis=-1)
    alt = plan.copy()
    for e, j in enumerate(before):
        alt[e, :j] = plan[e, :j, ::-1]
    assert np.any(alt != plan)
    for ids in batches(compact(np.stack([plan, alt]), gone)):
        np.testing.assert_array_equal(ids[0], ids[1])


def train(initial, streams, images, targets, drop=None, nominal=False, audit=False):
    replicas = len(streams)
    state = fresh({k: np.repeat(v, replicas, axis=0) for k, v in initial.items()})
    for i, ids in enumerate(batches(streams), 1):
        live = None if drop is None else ids != drop
        _, grads = model(state[0], images[ids], targets[ids], live,
                         divisor=B if nominal else ids.shape[1])
        step(state, grads, RATES[i-1], i)
        if audit:
            # Factual or masked pair, different raw input orders.
            for tensors in (grads, *state):
                for a in tensors.values():
                    assert np.isfinite(a).all() and np.array_equal(a[0], a[1])
    assert i == len(RATES)
    for tensors in state:
        assert all(np.isfinite(a).all() for a in tensors.values())
    return state[0]


def trial(seed, images, labels, out):
    rng = np.random.default_rng(seed)
    ids = rng.permutation(len(images))
    records, held = ids[:N], ids[N:]
    plan = np.stack([rng.permutation(records).reshape(-1, B) for _ in range(E)])
    initial = init(rng)
    targets = np.eye(10)[labels]
    gone = int(np.random.default_rng(71100 + seed).choice(records))
    draws = np.random.default_rng(81200 + seed).permuted(
        np.broadcast_to(plan, (DRAWS, *plan.shape)), axis=-1)
    check_controls(plan, draws, gone)
    audit_streams = np.stack([plan, draws[0]]).reshape(2, E, N)

    def evaluate(streams, **options):
        p = train(initial, streams, images, targets, **options)
        x = np.broadcast_to(images[held], (len(streams), len(held), 4, 16))
        preds = model(p, x)
        assert np.isfinite(preds).all()
        return preds

    A = evaluate(audit_streams, audit=True)[0]
    M = evaluate(audit_streams, drop=gone, audit=True)[0]
    packed = compact(draws, gone)
    C = evaluate(packed)
    D = evaluate(packed, nominal=True)
    # Compare one replay to a run with a singleton replica axis.
    single = evaluate(packed[:1])[0]
    np.testing.assert_allclose(single, C[0], atol=1e-10, rtol=0)
    np.savez_compressed(out / f"vision_{seed}.npz", seed=seed, gone=gone,
                        A=A, M=M, C=C, D=D, truth=labels[held], test_ids=held,
                        plan=plan)
    return np.mean(A.argmax(-1) == labels[held]), np.max(abs(single - C[0]))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=Path("raw"))
    cli.add_argument("--seeds", type=int, nargs="+", default=list(range(5, 25)))
    args = cli.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    check()
    data = load_digits()
    # Row-major, non-overlapping 4 by 4 patches.
    patches = (data.images / 16).reshape(-1, 2, 4, 2, 4).transpose(0, 1, 3, 2, 4)
    start = perf_counter()
    for seed in args.seeds:
        acc, err = trial(seed, patches.reshape(-1, 4, 16), data.target, args.out)
        print(f"seed {seed} audits passed, A accuracy {acc:.4f}, "
              f"max solo difference {err:.3g}, elapsed {perf_counter()-start:.1f}s",
              flush=True)
