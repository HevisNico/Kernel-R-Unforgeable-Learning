"""Small, deterministic NumPy reference implementation for the forward checks."""

import numpy as np


def initialize(rng, widths):
    """Independent continuous design, rounded to float64 in these experiments."""
    layers = []
    for m, n in zip(widths, widths[1:]):
        w = rng.normal(0.0, np.sqrt(2.0 / (m+n)), (m, n))
        b = rng.normal(0.0, 0.01, n)
        layers.append((w, b))
    return layers


def forward(net, x):
    """The optional leading dimension indexes independent replay runs."""
    a = [x]
    for w, b in net[:-1]:
        a.append(np.tanh(a[-1] @ w + b[..., None, :]))
    w, b = net[-1]
    logits = a[-1] @ w + b[..., None, :]
    return a, logits


def softmax(logits):
    tmp = np.exp(logits - logits.max(axis=-1, keepdims=True))
    return tmp / tmp.sum(axis=-1, keepdims=True)


def predict(net, x):
    return softmax(forward(net, x)[1])


def step(net, x, y, rate):
    """One simultaneous gradient step on mean softmax cross-entropy."""
    a, logits = forward(net, x)
    delta = (softmax(logits) - y) / x.shape[-2]
    updated = []
    for k in reversed(range(len(net))):
        w, b = net[k]
        dw = np.swapaxes(a[k], -1, -2) @ delta
        db = delta.sum(axis=-2)
        updated.append((w - rate * dw, b - rate * db))
        if k:
            delta = (delta @ np.swapaxes(w, -1, -2)) * (1 - a[k]**2)
    return updated[::-1]


def train(net, x, y, batches, rate):
    for ids in batches:
        # Reduction order depends only on the set. The caller handles empty blocks.
        ix = np.sort(ids, axis=-1)
        net = step(net, x[ix], y[ix], rate)
    return net
