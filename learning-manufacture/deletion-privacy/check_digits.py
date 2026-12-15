"""Numerical utility study on public data. Seeds here are for reproduction only.

The exact-real privacy statement uses hidden independent Gaussian randomness.
This experiment does not privatize data or make a certified private release.
"""

import numpy as np
from sklearn.datasets import load_digits

from frontier import batched, block, costs
from public_encoder import fit, forward


T = 32
TRIALS = 32
LAMBDA = 32.
RHO = 1/8
SENSITIVITY = 3/np.sqrt(2)


def statistics(features, labels):
    gram = features[:, :, None]*features[:, None, :]
    rhs = features[:, :, None]*np.eye(10)[labels, None, :]
    return np.concatenate([gram, rhs], axis=-1)


def heads(totals, width):
    """Project the first matrix onto the PSD cone and solve ridge regression."""
    gram = totals[..., :width]
    rhs = totals[..., width:]
    sym = (gram+gram.swapaxes(-1, -2))/2
    values, basis = np.linalg.eigh(sym)
    inv = 1/(np.maximum(0., values)+LAMBDA)
    return (basis*inv[..., None, :]) @ (basis.swapaxes(-1, -2) @ rhs)


def utility(totals, test, y):
    models = heads(totals, test.shape[1])
    correct = (test @ models).argmax(axis=-1) == y
    return correct.mean(axis=-1)


def sample(raw, test, y, cov, price, seed):
    """Share the base normal draws for the paired numerical comparison."""
    root = np.linalg.cholesky(cov)
    sigma = SENSITIVITY*np.sqrt(price/(2*RHO))
    rng = np.random.default_rng(seed)
    scores = []
    for _ in range(TRIALS):
        z = rng.normal(size=(T, raw.shape[1]*raw.shape[2]))
        noise = (root @ z).reshape(raw.shape)*sigma
        scores.append(utility(raw+noise, test, y))
    return np.array(scores)


def experiment(seed, images, labels, task):
    ids = np.random.default_rng(seed).permutation(len(images))
    public, pool, held = ids[:640], ids[640:1536], ids[1536:]
    assert (len(public), len(pool), len(held)) == (640, 896, 261)
    if task == "rotation":
        # Self-supervised public training uses no digit labels.
        rotations = [np.rot90(images[public].reshape(-1, 8, 8), k, axes=(1, 2))
                     for k in range(4)]
        x = np.concatenate(rotations).reshape(-1, 64)
        encoder, error = fit(x, np.repeat(np.arange(4), len(public)),
                             seed+100, epochs=18, classes=4)
    else:
        encoder, error = fit(images[public], labels[public], seed+100)
    z = forward(encoder, images)
    assert np.max(np.linalg.norm(z, axis=1)) <= 1+1e-14
    test = z[held]
    truth = labels[held]
    public_acc = (((test @ encoder["classifier"]).argmax(axis=1) == truth).mean()
                  if task == "digits" else None)
    rows = statistics(z[pool], labels[pool])
    # The sequence of public IDs is fixed before sampling any release noise.
    direct = np.stack([rows[t:].sum(axis=0) for t in range(T)])
    running = np.vstack((np.zeros((1, rows[0].size)),
                         np.cumsum(rows[:T-1].reshape(T-1, -1), axis=0)))
    incremental = rows.sum(axis=0)-running.reshape(direct.shape)
    residual = float(np.max(np.abs(direct-incremental)))
    assert residual < 1e-10
    clean = utility(direct, test, truth)
    # Verify noiseless postprocessing against direct fitting at both ends.
    for t in (0, T-1):
        active = z[pool[t:]]
        rhs = active.T @ np.eye(10)[labels[pool[t:]]]
        w = np.linalg.solve(active.T @ active+LAMBDA*np.eye(active.shape[1]), rhs)
        assert np.allclose(w, heads(direct[t], active.shape[1]), atol=1e-12)

    cov = batched(T, 4)
    assert costs(cov)[2] < 5
    # Public reproducible examples. The price ceilings are verified in certify.py.
    plain = block(T, 0)
    assert costs(plain)[2] < 4.06
    params = [(np.eye(T), T), (plain, 4.06), (cov, 5.),
              (np.eye(T), 2*T), (plain, 8.12)]
    averages = [sample(direct, test, truth, k, price, seed+900).mean()
                for k, price in params]
    row = (clean.mean(), *averages, error, residual)
    return (public_acc, *row) if task == "digits" else row


def main():
    x, y = load_digits(return_X_y=True)
    assert len(x) == 1797 and x.shape[1] == 64
    x = x/8-1
    for task in ("digits", "rotation"):
        print(task, "public pretraining")
        print("seed", "public_only" if task == "digits" else "",
              "clean fresh root coupled fresh_strict root_strict gradient_error update_error")
        results = []
        for seed in range(5):
            row = experiment(seed, x, y, task)
            print(seed, *(f"{v:.6f}" for v in row[:-2]),
                  *(f"{v:.3g}" for v in row[-2:]), flush=True)
            results.append(row)
        print("mean", *(f"{v:.6f}" for v in np.mean(results, axis=0)[:-2]), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
