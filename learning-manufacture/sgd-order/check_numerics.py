"""Independent small checks of the code used for the Digits experiment."""

from itertools import product
from math import log2
import numpy as np

from digits import (WIDTH, TAIL, alternate, public_batches, shortcuts, varied_batches,
                    robust_bound, score_bound)
from network import initialize, predict, step


def check_gradient():
    rng = np.random.default_rng(42)
    net = initialize(rng, (4, 3, 5, 3))
    x, y = rng.normal(size=(6, 4)), np.eye(3)[[1, 0, 0, 2, 1, 1]]
    new_net = step(net, x, y, 1.0)

    def loss():
        return -np.sum(np.log(predict(net, x))*y)/len(x)

    errors = []
    for layer, update in zip(net, new_net, strict=True):
        for p, q in zip(layer, update, strict=True):
            for i in np.ndindex(p.shape):
                original = p[i]
                h = 1e-5
                p[i] = original+h
                above = loss()
                p[i] = original-h
                below = loss()
                p[i] = original
                errors.append(abs(p[i]-q[i]-(above-below)/(2*h)))
    assert max(errors) < 1e-8
    print("Central differences: all", len(errors), "gradient entries within 1e-8")


def check_bounds():
    rng = np.random.default_rng(8)
    total = 0
    for _ in range(10):
        p = rng.integers(1, 8, size=(31, 5, 4)).astype(float)
        p /= p.sum(axis=2, keepdims=True)
        for eps in (0, 1/256, 1/16, 1/2):
            # Direct pair counts, independent of both bitset implementations.
            top = p.argmax(axis=2)
            ordered = np.sort(p, axis=2)
            strong = ordered[:, :, -1] - ordered[:, :, -2] > 2*eps
            distances = np.abs(p[:, None, :, 0] - p[None, :, :, 0])
            linked = np.max(distances, axis=-1) <= 2*eps
            conflict = ((top[:, None] != top[None, :]) &
                        strong[:, None] & strong[None, :]).any(axis=2)
            for neighbors, answer in ((linked, score_bound(p[:, :, 0], eps)),
                                      (~conflict, robust_bound(p, eps))):
                expected = log2(len(p)) - np.log2(neighbors.sum(axis=1)).mean()
                assert abs(expected-answer) < 1e-12
                total += 1
    print("Direct neighborhood bounds:", total)


def check_schedules():
    rng = np.random.default_rng(1)
    n = (TAIL+3)*WIDTH
    epochs = np.stack([rng.permutation(n).reshape(-1, WIDTH) for _ in range(3)])
    item = epochs[-1, 0, 0]
    fixed = [tuple(sorted(g)) for g in public_batches(epochs, item, True)]
    prefix = list(shortcuts(epochs, item))
    grid = np.array(list(product(range(WIDTH), repeat=TAIL)))
    suffix = list(varied_batches(epochs, item, grid))
    for k, choices in enumerate(grid):
        other = alternate(epochs, choices)
        expected = list(public_batches(other, item, False))
        actual = prefix + [batch[k] for batch in suffix]
        assert all(sorted(a) == sorted(b) for a, b in zip(expected, actual, strict=True))
        assert fixed == [tuple(sorted(g)) for g in public_batches(other, item, True)]
    print("Compact and pinned schedules checked:", len(grid))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_gradient()
    check_bounds()
    check_schedules()
