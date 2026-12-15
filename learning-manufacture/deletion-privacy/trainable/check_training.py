"""All-layer retraining on public Digits. Public seeds are for simulation only."""

from pathlib import Path
import sys

import numpy as np
from sklearn.datasets import load_digits

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from frontier import block, costs
from public_encoder import fit, forward, initialize


T, H = 32, 4
RADIUS = 1/8
C = 6.
RATE = .5
RHO = 1/8
DRAWS = 4
BASE = 4.06
SHARE = .6
PRICE = 12.


def pack(w):
    return np.concatenate([v.ravel() for v in w.values()])


def unpack(w, theta):
    out = {}
    i = 0
    for name, a in w.items():
        out[name] = theta[i:i+a.size].reshape(a.shape)
        i += a.size
    assert len(theta) == i
    return out


def clip(rows, radius):
    return rows/np.maximum(np.linalg.norm(rows, axis=1, keepdims=True)/radius, 1.)


def gradients(w, x, y):
    _, g = forward(w, x, y, per_example=True)
    return np.concatenate([g[k].reshape(len(y), -1) for k in w], axis=1)


def check_rows(w, x, y):
    g = gradients(w, x, y)
    for i, row in enumerate(g):
        _, ref = forward(w, x[i:i+1], y[i:i+1])
        np.testing.assert_allclose(row, pack({k: ref[k] for k in w}), atol=1e-12)
    _, avg = forward(w, x, y)
    np.testing.assert_allclose(g.mean(0), pack({k: avg[k] for k in w}), atol=1e-12)
    np.testing.assert_array_equal(pack(unpack(w, pack(w))), pack(w))


def refit(w, x, y, anchor, noise, radius=RADIUS):
    """Start over. Rows and noise are already in units of C."""
    theta = pack(w)
    for s in range(H):
        rows = anchor
        if s and radius:
            current = clip(gradients(unpack(w, theta), x, y)/C, 1.)
            if radius == np.inf:
                rows = current
            else:
                rows = anchor+clip(current-anchor, radius)
                assert np.max(np.linalg.norm(rows-anchor, axis=1)) <= radius+1e-13
                assert np.max(np.linalg.norm(rows, axis=1)) <= 1+1e-13
        theta -= RATE*(rows.sum(0)+noise[s])/len(y)
    return theta


def accuracy(w, theta, x, y):
    u = unpack(w, theta)
    return ((forward(u, x) @ u["classifier"]).argmax(1) == y).mean()


def check_coupling():
    """A synthetic replacement must cease to affect every refit after deletion."""
    rng = np.random.default_rng(515)
    w = initialize(741, width=9, features=9)
    x = rng.normal(size=(13, 64))
    y = rng.integers(10, size=13)
    other_x, other_y = x.copy(), y.copy()
    other_x[2] *= -1
    other_y[2] = (y[2]+3) % 10
    check_rows(w, x, y)
    reference = clip(gradients(w, x, y)/C, 1.)
    other = clip(gradients(w, other_x, other_y)/C, 1.)
    assert (np.linalg.norm(reference-other, axis=1) > 1e-10).sum() == 1
    for t in range(7):
        noise = rng.normal(size=(H, len(pack(w))))*.003
        first = refit(w, x[t:], y[t:], reference[t:], noise)
        second = refit(w, other_x[t:], other_y[t:], other[t:], noise)
        if t <= 2:
            assert np.linalg.norm(first-second) > 1e-9
        else:
            np.testing.assert_array_equal(first, second)


def simulate(seed, x, y):
    ids = np.random.default_rng(seed).permutation(len(y))
    public, pool, test = ids[:640], ids[640:1536], ids[1536:]
    w, err = fit(x[public], y[public], seed+100, epochs=3, width=9, features=9)
    assert err < 2e-8
    check_rows(w, x[public[:9]], y[public[:9]])
    n = len(pack(w))
    assert n == 1530
    zeros = np.zeros((H, n))
    anchor = clip(gradients(w, x[pool], y[pool])/C, 1.)
    public_grad = clip(gradients(w, x[public], y[public])/C, 1.)

    def score(theta):
        return accuracy(w, theta, x[test], y[test])

    initial = score(pack(w))
    extra = score(refit(w, x[public], y[public], public_grad, zeros))
    root = block(T, 0)
    assert costs(root)[2] < BASE
    assert BASE/SHARE+RADIUS**2*T*H/(1-SHARE) < PRICE
    sigma = 2/np.sqrt(2*RHO)
    fresh = sigma*np.sqrt(T*H)
    joint = sigma*np.sqrt(PRICE)
    single = sigma*np.sqrt(BASE)
    factor = np.linalg.cholesky(root)
    rng = np.random.default_rng(1340+seed)
    clean, noisy = [], []
    for draw in range(DRAWS):
        z = rng.normal(size=(T, H, n))
        common = factor @ rng.normal(size=(T, n))
        mix = np.sqrt(SHARE)*common[:, None, :]+np.sqrt(1-SHARE)*z
        for t in range(T):
            active = pool[t:]
            args = w, x[active], y[active], anchor[t:]
            if not draw:
                plain = refit(*args, zeros, np.inf)
                bounded = refit(*args, zeros)
                clean.append((score(plain), score(bounded)))
                if not t:
                    u = unpack(w, bounded)
                    assert all(np.linalg.norm(u[k]-w[k]) > 1e-10 for k in w)
                    assert np.linalg.norm(bounded-refit(*args, zeros, 0)) > 1e-6
            fixed = pack(w)-H*RATE*(anchor[t:].sum(0)+single*common[t])/len(active)
            a = refit(*args, fresh*z[t], np.inf)
            b = refit(*args, fresh*z[t])
            c = refit(*args, joint*mix[t])
            noisy.append((score(a), score(b), score(c), score(fixed)))
            if not draw and t in (1, T//2, T-1):
                # Recompute every reference row using only survivors.
                rebuilt = clip(gradients(w, x[active], y[active])/C, 1.)
                direct = refit(w, x[active], y[active], rebuilt, joint*mix[t])
                np.testing.assert_allclose(c, direct, atol=1e-12, rtol=1e-12)
                # Reusing a constant reference is exactly one longer step.
                one = refit(*args, np.tile(single*common[t], (H, 1)), 0)
                np.testing.assert_allclose(one, fixed, atol=1e-12, rtol=1e-12)
    return (initial, extra, *np.mean(clean, axis=0), *np.mean(noisy, axis=0))


def main():
    x, y = load_digits(return_X_y=True)
    assert x.shape == (1797, 64)
    print("releases", T, "steps", H, "noise_panels", DRAWS)
    print("seed initial public_extra clean_full clean_bounded fresh_full fresh_bounded "
          "correlated_bounded one_gradient")
    rows = []
    for seed in range(5):
        row = simulate(seed, x/8-1, y)
        print(seed, *(f"{v:.6f}" for v in row), flush=True)
        rows.append(row)
    print("mean", *(f"{v:.6f}" for v in np.mean(rows, axis=0)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1:] == ["--smoke"]:
        check_coupling()
        print("synthetic replay: 3 affected fits, 4 exactly matching fits after removal")
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit("usage: python -B trainable/check_training.py [--smoke]")
