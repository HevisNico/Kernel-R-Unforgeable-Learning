"""Small attention encoder for a reproducible public-data experiment.

The backbone uses eight row tokens, one pre-norm Transformer block, and
a tanh projection. The public pretraining classifier is discarded.
"""

import numpy as np


def initialize(seed, width=24, features=24, classes=10):
    rng = np.random.default_rng(seed)

    def matrix(a, b):
        return rng.normal(size=(a, b))*np.sqrt(2/(a+b))

    return dict(patch=matrix(8, width), position=rng.normal(0, .35, (8, width)),
                qkv=matrix(width, 3*width), out=matrix(width, width),
                up=matrix(width, 2*width), down=matrix(2*width, width),
                pool=matrix(8*width, features), classifier=matrix(features, classes))


def softmax(x):
    p = np.exp(x-x.max(axis=-1, keepdims=True))
    return p/p.sum(axis=-1, keepdims=True)


def norm(x):
    centered = x-x.mean(axis=-1, keepdims=True)
    scale = ((centered**2).mean(axis=-1, keepdims=True)+1e-5)**-.5
    return centered*scale, scale


def backward_norm(grad, z, scale):
    return scale*(grad-grad.mean(-1, keepdims=True)-z*(z*grad).mean(-1, keepdims=True))


def forward(w, images, targets=None, *, per_example=False):
    """Return features or (mean loss, gradients), optionally one gradient per row."""
    batch = len(images)
    patches = images.reshape(batch, 8, 8)
    tokens = patches @ w["patch"]+w["position"]
    width = tokens.shape[-1]
    heads = 3
    d = width//heads
    u, su = norm(tokens)
    q, k, v = (u @ w["qkv"]).reshape(batch, 8, 3, heads, d).transpose(2, 0, 3, 1, 4)
    weights = softmax((q @ k.swapaxes(-1, -2))/np.sqrt(d))
    mixed = (weights @ v).transpose(0, 2, 1, 3).reshape(batch, 8, width)
    skip = tokens+mixed @ w["out"]
    a, sa = norm(skip)
    h = np.tanh(a @ w["up"])
    flat = (skip+h @ w["down"]).reshape(batch, -1)
    embedding = np.tanh(flat @ w["pool"])
    if targets is None:
        return embedding/np.maximum(np.linalg.norm(embedding, axis=1, keepdims=True), 1.0)

    def outer(x, y):
        if per_example:
            if x.ndim == 2:
                return x[:, :, None]*y[:, None, :]
            return x.swapaxes(-1, -2) @ y
        return x.reshape(-1, x.shape[-1]).T @ y.reshape(-1, y.shape[-1])

    probs = softmax(embedding @ w["classifier"])
    loss = -np.log(probs[np.arange(batch), targets]).mean()
    dy = (probs-np.eye(probs.shape[-1])[targets])/(1 if per_example else batch)
    g = {"classifier": outer(embedding, dy)}
    dp = (dy @ w["classifier"].T)*(1-embedding**2)
    g["pool"] = outer(flat, dp)
    dz = (dp @ w["pool"].T).reshape(tokens.shape)
    g["down"] = outer(h, dz)
    dh = (dz @ w["down"].T)*(1-h**2)
    g["up"] = outer(a, dh)
    db = dz+backward_norm(dh @ w["up"].T, a, sa)
    g["out"] = outer(mixed, db)
    dm = (db @ w["out"].T).reshape(batch, 8, heads, d).transpose(0, 2, 1, 3)
    dv = weights.swapaxes(-1, -2) @ dm
    dw = dm @ v.swapaxes(-1, -2)
    ds = weights*(dw-(weights*dw).sum(-1, keepdims=True))/np.sqrt(d)
    dq, dk = ds @ k, ds.swapaxes(-1, -2) @ q
    joint = np.stack((dq, dk, dv), axis=3).transpose(0, 2, 3, 1, 4)
    joint = joint.reshape(batch, 8, 3*width)
    g["qkv"] = outer(u, joint)
    dt = db+backward_norm(joint @ w["qkv"].T, u, su)
    g["patch"] = outer(patches, dt)
    g["position"] = dt if per_example else dt.sum(axis=0)
    return loss, g


def check_gradient(w, x, y):
    rng = np.random.default_rng(413)
    _, gradient = forward(w, x, y)
    worst = 0.0
    for name in w:
        d = rng.normal(size=w[name].shape)
        d /= np.linalg.norm(d)
        h = 1e-5
        plus = forward({**w, name: w[name]+h*d}, x, y)[0]
        minus = forward({**w, name: w[name]-h*d}, x, y)[0]
        worst = max(worst, abs((plus-minus)/(2*h)-np.sum(gradient[name]*d)))
    assert worst < 2e-8
    return worst


def fit(x, y, seed, epochs=36, classes=10, *, width=24, features=24):
    w = initialize(seed, width=width, features=features, classes=classes)
    discrepancy = check_gradient(w, x[:11], y[:11])
    rng = np.random.default_rng(seed+1)
    m, v = ({name: np.zeros_like(w[name]) for name in w} for _ in range(2))
    t = 0
    for _ in range(epochs):
        for ix in np.array_split(rng.permutation(len(x)), 10):
            t += 1
            _, g = forward(w, x[ix], y[ix])
            for name in w:
                m[name] = .9*m[name]+.1*g[name]
                v[name] = .999*v[name]+.001*g[name]**2
                w[name] -= .003*(m[name]/(1-.9**t))/(np.sqrt(v[name]/(1-.999**t))+1e-8)
    return w, discrepancy
