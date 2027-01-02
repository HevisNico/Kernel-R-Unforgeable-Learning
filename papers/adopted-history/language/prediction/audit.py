"""Exploratory controls added after the fixed evaluation. No retuning."""
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
import transfer as tr
from sensitivity import fits
from predictor import fit, stream


def row(W):
    return np.linalg.matrix_power(W, 4)[0]


def scale_matched():
    vectors = []
    for seed in range(42, 74):
        ordered, shuffled, weak, reverse = fits(seed)
        gain = np.linalg.norm(row(ordered))
        v = row(shuffled)
        vectors.append(v*gain/np.linalg.norm(v))
    return vectors


def independent():
    z, rng = stream()
    # Same slow and fast sensors. Replace the shared offset on the fast
    # measurement by an independent one of the same variance.
    z[:, 2] += rng.normal(size=len(z)) - (z[:, 1]-z[:, 0])
    return np.linalg.lstsq(z[:-1], z[1:], rcond=None)[0].T


def blank(path, fresh, side, w):
    W, H, bg = tr.prepare(path, fresh)
    J, E = H[:4], H[-4:]
    Y = .6*tr.cp.BASIS[side] + .4*tr.cp.BASIS[1-side]
    source = W + (Y-tr.cp.soft(E @ W.T)).T @ E/128
    P = tr.cp.soft(2*(J @ source.T))
    teacher = bg + P.T @ J/128
    P = tr.cp.soft(2*(J @ teacher.T))
    memory = tr.store.unpack(tr.store.pack(P.T @ J/128))
    obs, g = tr.project(bg, memory[None])
    mass = tr.cp.soft(obs @ w)
    return (H[:12] @ (bg+3*mass.T @ g).T).argmax(axis=1)


def main(path):
    v = scale_matched()
    W = fit()
    base = row(W)
    random_rows = np.random.default_rng(179).normal(size=(128,3))
    random_rows *= np.linalg.norm(base)/np.linalg.norm(random_rows,axis=1,keepdims=True)
    print("Ordered step-four coefficients", *(f"{x:.6f}" for x in base))
    print("Eigenvalue magnitudes", *(f"{x:.6f}" for x in sorted(abs(np.linalg.eigvals(W)))))
    other = row(independent())
    labels = np.arange(512)
    for fresh in (False, True):
        total = np.zeros(len(v)+3+len(random_rows), dtype=int)
        print("new" if fresh else "original")
        for side in (0, 1):
            print("  no report, installed", tr.cp.NAMES[side], "winners", *blank(path, fresh, side, base))
            obs, scale, baseline, _ = tr.collect(path, fresh, side, labels)
            # Same fitted coefficients, changing the observation interface.
            for k, w in enumerate([base[[0, 2, 1]], other, np.maximum(base, 0), *v, *random_rows]):
                output = tr.expression(obs @ w, scale, baseline, labels)
                total[k] += int((output>0).sum())
        print("  swapped inputs / independent offsets / positive readout", *total[:3])
        ordered_hits = 1007 if fresh else 1024
        for key, block in (("scale-matched shuffled", total[3:35]),
                           ("random rows", total[35:])):
            print(" ", key, "min median max", block.min(), np.median(block), block.max(),
                  "at or above ordered", int((block>=ordered_hits).sum()), "of", len(block))
            print(" ", *block)


if __name__ == "__main__":
    main(sys.argv[1])
