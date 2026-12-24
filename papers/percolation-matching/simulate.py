"""Measure single-graph quantities, not the optimisation over bijections.

Uniform simple cubic graphs via rejection of non-simple pairings. Edge
retention is 10/19. See README for the full experiment and dependencies.
"""
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components


def sample(n, rng):
    assert n % 2 == 0
    while True:
        endpoints = rng.permutation(3 * n).reshape(-1, 2) // 3
        v, w = endpoints.T
        if np.any(v == w):
            continue
        key = n * np.minimum(v, w) + np.maximum(v, w)
        if np.unique(key).size == key.size:
            break
    edges = endpoints[rng.integers(0, 19, size=len(endpoints)) < 10]
    v, w = edges.T
    adj = csr_matrix((np.ones(len(v), dtype=np.int8), (v, w)), shape=(n, n))
    count, labels = connected_components(adj, directed=False)
    sizes = np.bincount(labels)
    ranks = np.bincount(labels[v], minlength=count) - sizes + 1
    assert (ranks >= 0).all() and ranks.sum() == len(v) - n + count
    largest = sizes.argmax()
    return int(sizes[largest]), int(2 * ranks.sum()), int(2 * ranks[largest])


def main():
    rng = np.random.Generator(np.random.PCG64(23122026))
    print("Bond retention 10/19. Counts from one graph per row.")
    print("n run largest twice_rank twice_rank_largest")
    for n in (100_000, 1_000_000):
        rows = []
        for i in range(1, 7):
            row = sample(n, rng)
            print(n, i, *row)
            rows.append(row)
        means = np.mean(rows, axis=0) / n
        print("Mean fractions", *(f"{v:.8f}" for v in means))
    print("Limiting fractions 0.27100000 0.00100000 0.00100000")
    print("These diagnostics do not measure optimal matches or edit distances.")


if __name__ == "__main__":
    main()
