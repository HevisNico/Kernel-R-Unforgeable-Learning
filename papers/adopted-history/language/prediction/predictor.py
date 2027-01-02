"""Fit next-sample prediction on one scalar stream. No language dependencies."""
import numpy as np


def stream(seed=42, persistence=.9, count=100_000):
    rng = np.random.default_rng(seed)
    y = x = 0.
    rows = []
    scale = np.sqrt(1-persistence**2)
    for innovation, offset in rng.normal(size=(count+257, 2)):
        y = persistence*y + scale*innovation
        new = .8*x + .2*y
        fast = .75*new + .25*x
        slow = .25*new + .75*x
        rows.append((slow, slow+offset, fast+offset))
        x = new
    return np.array(rows[256:]), rng


def fit(seed=42, persistence=.9, shuffle=False):
    data, rng = stream(seed, persistence)
    past, future = data[:-1], data[1:]
    if shuffle:
        future = rng.permutation(future)
    # Minimum-norm solution. No restrictions on any of the nine entries.
    return np.linalg.lstsq(past, future, rcond=None)[0].T


def tick(state, weights):
    """Same autonomous update on every row. No clock or external inputs."""
    return state @ weights.T


if __name__ == "__main__":
    np.set_printoptions(precision=6, suppress=True)
    for title, matrix in [("ordered", fit()), ("shuffled", fit(shuffle=True)),
                          ("weak persistence", fit(persistence=.1))]:
        print(title)
        print(matrix)
