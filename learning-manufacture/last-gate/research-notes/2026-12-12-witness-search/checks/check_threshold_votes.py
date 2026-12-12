"""Finite checks for a real threshold of arbitrary one-hot parities."""
from fractions import Fraction
from itertools import product

import numpy as np


def table(k, x):
    return 1 if x == 0 else (-1 if k & (1 << (x - 1)) else 1)


def chi(row, y):
    return int(np.prod([table(k, x) for k, x in zip(row, y)]))


def cancellation():
    # On a ternary row 1 = u + v - uv with u(1) = v(2) = -1.
    # On two rows first use u, then expand the constant in (v - uv)*1.
    half = [((1, 0), 1)] + [
        ((p, r), a * b) for p, a in [(2, 1), (3, -1)]
        for r, b in [(1, 1), (2, 1), (3, -1)]
    ]
    huge = 10**8
    chars = [(0,) * 4] + [p + r for p, a in half for r, b in half]
    coeff = np.array([1 - huge] + [huge * a * b for p, a in half for r, b in half],
                     dtype=np.int64)
    words = list(product(range(3), repeat=4))
    values = np.array([[chi(row, y) for row in chars] for y in words])
    assert np.all(values @ coeff == 1)

    pairs = words  # Two symbols for the input half and two for its partner.
    half_values = np.array([[chi(p, t[:2]) for p, a in half] for t in pairs])
    names = np.array([p for p, a in half])
    bits = np.array([a for p, a in half])
    assert np.all(half_values @ bits == 1)
    same = np.array([
        [all(table(k, t[i]) == table(k, t[i + 2]) for i, k in enumerate(p))
         for p, a in half] for t in pairs
    ])
    far = (names != 0).sum(axis=1) == 2
    good = ~np.any(same[:, far], axis=1)
    assert good.sum() == 18

    # The first voter is constant. Radius 3 on four rows omits just the 2+2 terms.
    agrees = half_values * same * bits[None, :]
    kept = 1 - np.outer(far, far).astype(int)
    G = 1 - huge + huge * (agrees @ kept @ agrees.T)
    assert np.max(np.abs(G[good, :])) == np.max(np.abs(G[:, good])) == 1
    assert np.max(np.abs(G)) == 4 * huge - 1

    # Normalize for uniform probability on each side before taking the SVD.
    scale = len(pairs)
    u, s, vt = np.linalg.svd(G / scale, full_matrices=False)
    threshold = 1e4
    discard = s > threshold
    assert discard.sum() == 1
    P = scale * ((u[:, ~discard] * s[~discard]) @ vt[~discard, :])
    err = np.abs(P - G)[np.ix_(good, good)].max()
    assert err <= discard.sum() / threshold + 1e-6
    print(f"Terms {len(chars)} constant on {len(words)} words, max coefficient {huge}")
    print(f"Good half-pairs {good.sum()}/{len(pairs)}, max near sum {abs(G).max()}")
    print("Removed one singular value above 10000, error at most 0.000101 on good pairs")


def restrictions():
    rng = np.random.default_rng(51561)
    q, m, t, radius = 60, 6, 13, 3
    split = m // 2
    terms = rng.choice([-1, 1], (t, m, q))
    terms[:, :, 0] = 1
    for j in range(1, 6):
        end = m - j % 3 - 1
        terms[j, :end] = terms[0, :end]
    weights = rng.integers(-300, 301, t)
    differs = (terms[:, None] != terms[None, :]).any(axis=3)
    far = differs.sum(axis=2) > radius
    assert differs[:, :, :split].any(axis=2)[far].all()
    assert differs[:, :, split:].any(axis=2)[far].all()
    corners = np.array(list(product([0, 1], repeat=m)))
    rows = np.arange(m)
    omitted = kept = 0
    for _ in range(120):
        y, z = rng.integers(q, size=(2, m))
        sig = terms[:, rows, y] * terms[:, rows, z]
        vals = weights * terms[:, rows, y].prod(axis=1)
        equal = sig[:, None, :] == sig[None, :, :]
        left = equal[:, :, :split].all(axis=2)
        right = equal[:, :, split:].all(axis=2)
        same = left & right
        good_l = ~(left & far).any(axis=1)
        good_r = ~(right & far).any(axis=1)
        whole = same @ vals
        near = (same & ~far) @ vals
        either = good_l | good_r
        assert np.all(near[either] == whole[either])
        first = ~np.tril(same, -1).any(axis=1)
        mask = first & good_l & good_r

        cube = np.where(corners, z, y)
        scores = terms[:, rows, cube].prod(axis=2).T @ weights
        basis = np.where(corners[None, :, :], sig[:, None, :], 1).prod(axis=2)
        assert np.array_equal(basis @ scores, whole * len(corners))
        assert np.max(np.abs(whole)) <= np.max(np.abs(scores))
        assert vals.sum() == whole[first].sum()
        assert vals.sum() - near[mask].sum() == whole[first & ~mask].sum()
        assert scores[0]**2 * len(corners) <= t * (scores @ scores)
        omitted += (first & ~mask).sum()
        kept += mask.sum()
    assert omitted and kept
    print(f"Restrictions 120 on 60 symbols, retained {kept}, dropped {omitted}")


def noise():
    # Uniform resampling on a ternary cube. Enumerate scores for both noise steps.
    rng = np.random.default_rng(6137)
    words = list(product(range(3), repeat=4))
    chars = list(product(range(4), repeat=4))
    values = np.array([[chi(row, y) for row in chars] for y in words])
    single = (np.eye(3) * 3 + 1) / 6
    kernel = np.kron(np.kron(single, single), np.kron(single, single))
    for _ in range(100):
        t = int(rng.integers(1, 10))
        F = values[:, rng.integers(len(chars), size=t)] @ rng.integers(-7, 8, t)
        H = F.astype(float)**2
        assert np.all(H <= t * (kernel @ H) + 1e-7)
        assert np.all(H <= t**2 * (kernel @ (kernel @ H)) + 1e-7)
        assert np.mean(H * H) <= t**8 * np.mean(H)**2 + 1e-7
    assert 3 * 60 < 256
    assert Fraction(3, 4)**3 / 2 > Fraction(9, 20)**2
    assert (Fraction(9, 20) - Fraction(1, 8))**2 / 5 > Fraction(1, 64)
    print("Noise and fourth moments 100, error constant checked exactly")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cancellation()
    restrictions()
    noise()
