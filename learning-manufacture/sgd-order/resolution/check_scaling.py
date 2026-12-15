"""All 12-pass binary choices on a small, unmodified Digits subset.

This is a numerical scaling test at initialization, separate from the
trained classifier in check_digits.py. No order inference is performed.
"""

from pathlib import Path
import sys

import numpy as np
from sklearn.datasets import load_digits

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from network import initialize, predict, step, train


E = 12
COUNT = 2**E
CHUNK = 128
WIDTH = 8


def combine(net, direction, weight):
    return [tuple(x+weight*y for x, y in zip(pair, delta, strict=True))
            for pair, delta in zip(net, direction, strict=True)]


def subtract(left, right):
    return combine(left, right, -1.0)


def derivative(function, net, direction):
    """Directional derivative by a complex step."""
    h = 1e-22
    out = function(combine(net, direction, 1j*h))
    return [tuple(x.imag/h for x in pair) for pair in out]


def leading(net, x, y, test, blocks):
    """D probability applied to the difference of the two H2 G1 terms."""
    def gradient(model, batch):
        return subtract(model, step(model, x[batch], y[batch], 1.0))

    def term(first, second, _):
        return derivative(lambda u: gradient(u, second), net, gradient(net, first))

    direction = subtract(term(*blocks[1]), term(*blocks[0]))
    h = 1e-22
    return predict(combine(net, direction, 1j*h), test)[0, 0].imag/h


def groups(records):
    # The first row is removed on each pass. The middle batch
    # exchanges its first two records before removal.
    original = np.stack((records, records.copy())).reshape(2, 3, WIDTH)
    original[1, 1, :2] = original[1, 1, 1::-1]
    assert np.array_equal(*np.sort(original, axis=-1))
    compact = original.reshape(2, -1)[:, 1:]
    return [[np.sort(r[i:i+WIDTH]) for i in range(0, len(r), WIDTH)]
            for r in compact]


def replay(net, x, y, test, blocks, rates):
    lookup = [np.stack(pair) for pair in zip(*blocks, strict=True)]
    # Up to CHUNK prefixes, double the rows at each depth. Thereafter
    # keep the prefixes together and visit each possible suffix.
    model = net
    depth = CHUNK.bit_length()-1
    for e, rate in enumerate(rates[:depth]):
        index = np.arange(2**(e+1))
        if e:
            model = [(w[index//2], b[index//2]) for w, b in model]
        model = train(model, x, y, (t[index % 2] for t in lookup), float(rate))

    def visit(prefix, tail):
        if not len(tail):
            scores = predict(prefix, test)
            assert scores.dtype == x.dtype
            return scores[:, 0, 0, None]
        return np.concatenate([visit(train(prefix, x, y, batches, float(tail[0])),
                                     tail[1:]) for batches in blocks], axis=1)

    values = visit(model, rates[depth:]).ravel()
    assert len(values) == COUNT
    for word in (0, 137, COUNT//2, COUNT-1):
        m = net
        for e, rate in enumerate(rates):
            batches = blocks[(word >> (E-1-e)) & 1]
            m = train(m, x, y, batches, float(rate))
        tol = 1e-12 if x.dtype == np.float64 else 1e-5
        assert abs(values[word]-predict(m, test)[0, 0]) < tol
    return values


def schedule(delta):
    base = np.exp2(-np.arange(1, E+1, dtype=float))
    a = np.sqrt(base+delta*base**1.5)
    a /= a.sum()
    # Adjacent lexicographic words differ first at a rising bit and then
    # switch all remaining bits from one to zero.
    diffs = a**2
    for i in range(E-1):
        diffs[i] -= np.sum(a[i+1:]**2)
    assert np.all(diffs > 0)
    steps = np.arange(1, COUNT)
    return a, diffs[E-1-np.log2(steps & -steps).astype(int)]


def run(x, y, seed):
    rng = np.random.default_rng(seed)
    ids = rng.permutation(len(x))
    blocks = groups(ids[:3*WIDTH])
    test = x[ids[3*WIDTH:3*WIDTH+1]]
    net = [(w, np.zeros_like(b)) for w, b in initialize(rng, (64, 32, 16, 10))]
    c = leading(net, x, y, test, blocks)
    assert c != 0 and np.isfinite(c)
    for delta, eta in ((0, 1/16), (1, 1/16), (1, 1/64), (1, 1/256)):
        a, linear = schedule(delta)
        p = replay(net, x, y, test, blocks, eta*a)
        ratio = np.diff(p)/(eta**2*c*linear)
        gap = np.min(np.diff(np.sort(p)))
        print(seed, delta, eta, f"{c:.6g}", f"{ratio.min():.6g}", f"{ratio.max():.6g}",
              np.count_nonzero(ratio <= 0), f"{gap:.6g}",
              f"{gap*COUNT/eta**2:.6g}", len(np.unique(p)), flush=True)
    # A finite precision control. No high-precision separation is assumed
    # to survive conversion of the training itself to binary32.
    def cast(u):
        return u.astype(np.float32)

    p32 = replay([(cast(w), cast(b)) for w, b in net], cast(x), cast(y),
                 cast(test), blocks, schedule(1)[0]/16)
    print("float32_count", seed, len(np.unique(p32)), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    x, y = load_digits(return_X_y=True)
    print("seed delta eta coefficient min_ratio max_ratio nonpositive "
          "gap scaled_gap count")
    for seed in range(5):
        run(x/16, np.eye(10)[y], seed)
