"""Two-block causal Transformer on characters from three Kernel R documents.

Run with Python and NumPy. Each leading array index is a separate model.
"""
import os

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import argparse
import hashlib
import math
import re
import time
from pathlib import Path

import numpy as np

ALPHABET = "abcdefghijklmnopqrstuvwxyz "
VOCAB, LENGTH, WIDTH, HIDDEN = len(ALPHABET), 6, 12, 24
N, BATCH, EPOCHS, TEST, DRAWS = 128, 8, 8, 128, 64
STEPS = N // BATCH * EPOCHS
DECAY, MAX_LR = 0.01, 0.006
LR = MAX_LR * (0.05 + 0.95 * (1 + np.cos(np.linspace(0, np.pi, STEPS))) / 2)
CAUSAL = np.triu(np.full((LENGTH, LENGTH), -np.inf), 1)
ONE_HOT = np.eye(VOCAB)


def transpose(x):
    return x.swapaxes(-1, -2)


def norm(h):
    x = h - h.mean(-1, keepdims=True)
    s = np.sqrt((x * x).mean(-1, keepdims=True) + 1e-5)
    return x / s, s


def norm_backward(g, z, s):
    return (g - g.mean(-1, keepdims=True) - z * (z * g).mean(-1, keepdims=True)) / s


def softmax(x):
    t = np.exp(x - x.max(-1, keepdims=True))
    return t / t.sum(-1, keepdims=True)


# Repository base 6562e70cb35a038d0a7692d040db133fb84b21ba.
SOURCES = {
    "README.md": "9801e294ab0d312e9eb439ae769377b52c66af5d40b94d10b4412b5e68799eb6",
    "deletion.md": "1760282a93f81d5748e157aa3ac8302eb671cff82da5e5dc0e653b34da653d29",
    "resolution/README.md": "a61f49e07f73acd28acf57f9c3e676b28da33584e278d8c798fd4ce23030f0ae",
}


def catalogue(root):
    """Split each document into disjoint windows. Exclude all repeated contexts."""
    chunks = []
    for path, digest in SOURCES.items():
        raw = (root / "learning-manufacture" / "sgd-order" / path).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Unexpected document bytes for {path}. Check the base revision and LF endings.")
        text = raw.decode("utf-8").lower()
        text = re.sub(r"```.*?```|\$\$.*?\$\$|\$[^$\n]*\$|`[^`\n]*`", " ", text, flags=re.S)
        text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
        text = re.sub(r"[^a-z]+", " ", text).strip()
        tokens = np.array([ALPHABET.index(ch) for ch in text])
        stop = len(tokens) // (LENGTH + 1) * (LENGTH + 1)
        chunks.append(tokens[:stop].reshape(-1, LENGTH + 1))
    rows = np.concatenate(chunks)
    _, idx, counts = np.unique(rows[:, :LENGTH], axis=0, return_index=True, return_counts=True)
    eligible = rows[np.sort(idx[counts == 1])]
    print("Nonoverlapping windows", len(rows), "unique-context windows", len(eligible))
    if len(eligible) < N + TEST:
        raise ValueError("Insufficient unique contexts")
    return eligible


def initialize(rng):
    block_shapes = [(WIDTH, 3 * WIDTH), (WIDTH, WIDTH), (WIDTH, HIDDEN), (HIDDEN, WIDTH)]
    shapes = [(VOCAB, WIDTH), (LENGTH, WIDTH), *block_shapes, *block_shapes, (WIDTH, VOCAB)]
    return [rng.standard_normal((1, i, j)) / np.sqrt(i) for i, j in shapes]


def block(w, h0):
    """Pre-normalized single-head attention and tokenwise feed-forward layer."""
    wqkv, wo, w1, w2 = w
    replicas, size = h0.shape[0], h0.shape[1] // LENGTH
    n0, s0 = norm(h0)
    q, k, v = np.split((n0 @ wqkv).reshape(replicas, size, LENGTH, 3 * WIDTH), 3, -1)
    attn = softmax((q @ transpose(k)) / np.sqrt(WIDTH) + CAUSAL)
    mix = (attn @ v).reshape(replicas, size * LENGTH, WIDTH)
    h1 = h0 + mix @ wo
    n1, s1 = norm(h1)
    a = np.tanh(n1 @ w1)

    def backward(dh2):
        g2 = transpose(a) @ dh2
        da = (dh2 @ transpose(w2)) * (1 - a * a)
        g1 = transpose(n1) @ da
        dh1 = dh2 + norm_backward(da @ transpose(w1), n1, s1)
        go = transpose(mix) @ dh1
        dm = (dh1 @ transpose(wo)).reshape(replicas, size, LENGTH, WIDTH)
        dv = transpose(attn) @ dm
        ds = dm @ transpose(v)
        ds = (ds - (ds * attn).sum(-1, keepdims=True)) * attn / np.sqrt(WIDTH)
        dq, dk = ds @ k, transpose(ds) @ q
        dqkv = np.concatenate([dq, dk, dv], axis=-1).reshape(replicas, size * LENGTH, 3 * WIDTH)
        gqkv = transpose(n0) @ dqkv
        dh0 = dh1 + norm_backward(dqkv @ transpose(wqkv), n0, s0)
        return dh0, [gqkv, go, g1, g2]

    return h1 + a @ w2, backward


def model(w, seq, live=None, divisor=None):
    """Predict all six next tokens, or return masked cross entropy and gradients."""
    replicas, size = seq.shape[:2]
    emb, pos, wu = w[0], w[1], w[-1]
    x = ONE_HOT[seq[:, :, :LENGTH]].reshape(replicas, size * LENGTH, VOCAB)
    h0 = (x @ emb).reshape(replicas, size, LENGTH, WIDTH) + pos[:, None]
    h1, back1 = block(w[2:6], h0.reshape(replicas, size * LENGTH, WIDTH))
    h2, back2 = block(w[6:10], h1)
    n2, s2 = norm(h2)
    p = softmax(n2 @ wu).reshape(replicas, size, LENGTH, VOCAB)
    if live is None:
        return p

    targets = ONE_HOT[seq[:, :, 1:]]
    live = live[:, :, None, None]
    denominator = (size if divisor is None else divisor) * LENGTH
    loss = -(targets * live * np.log(p)).sum((1, 2, 3)) / denominator
    dp = ((p - targets) * live / denominator).reshape(replicas, size * LENGTH, VOCAB)
    gu = transpose(n2) @ dp
    dh2 = norm_backward(dp @ transpose(wu), n2, s2)
    dh1, second = back2(dh2)
    dh0, first = back1(dh1)
    return loss, [transpose(x) @ dh0, dh0.reshape(replicas, size, LENGTH, WIDTH).sum(1),
                  *first, *second, gu]


def adamw(w, m, v, gradients, step):
    rate = LR[step - 1]
    m = [0.9 * u + 0.1 * d for u, d in zip(m, gradients)]
    v = [0.999 * u + 0.001 * d * d for u, d in zip(v, gradients)]
    w = [(1 - rate * DECAY) * x - rate * (u / (1 - 0.9**step))
         / (np.sqrt(z / (1 - 0.999**step)) + 1e-8) for x, u, z in zip(w, m, v)]
    return w, m, v


def batches(ids):
    """Cut each epoch into consecutive batches and only then sort by row ID."""
    for epoch in ids.transpose(1, 0, 2):
        for start in range(0, ids.shape[-1], BATCH):
            yield np.sort(epoch[:, start:start + BATCH], axis=-1)


def train(net, data, ids, mask=-1, nominal=False, record=False):
    """Each replica starts from a copy of the same initialization."""
    w = [np.repeat(x, len(ids), axis=0) for x in net]
    m = [np.zeros_like(x) for x in w]
    v = [np.zeros_like(x) for x in w]
    trace = []
    for step, rows in enumerate(batches(ids), 1):
        _, g = model(w, data[rows], rows != mask, BATCH if nominal else None)
        w, m, v = adamw(w, m, v, g, step)
        if record:
            trace.append(np.concatenate([a.ravel() for a in w + m + v + g]))
    if step != STEPS:
        raise ValueError("Unexpected update count")
    return w, trace


def checks():
    rng = np.random.default_rng(108)
    w = initialize(rng)
    data = rng.integers(VOCAB, size=(1, 5, LENGTH + 1))
    live = np.array([[1, 0, 1, 1, 1]])
    _, g = model(w, data, live, BATCH)
    errors = []
    for j in range(len(w)):
        for _ in range(4):
            direction = rng.normal(size=w[j].shape)
            direction /= np.linalg.norm(direction)
            val = []
            for sign in [1, -1]:
                tmp = w.copy()
                tmp[j] = w[j] + sign * 1e-5 * direction
                val.append(model(tmp, data, live, BATCH)[0][0])
            errors.append(abs((val[0] - val[1]) / 2e-5 - (g[j] * direction).sum()))
    if not max(errors) < 1e-8:
        raise ValueError("Gradient check failed")
    for pos in range(1, LENGTH):
        other = data.copy()
        other[:, :, pos:] = (other[:, :, pos:] + 1) % VOCAB
        np.testing.assert_array_equal(model(w, data)[:, :, :pos], model(w, other)[:, :, :pos])

    # Independent scalar AdamW recurrence, including zero and sign changes.
    x, m, v = 0.23, 0.0, 0.0
    state = ([np.array([x])], [np.zeros(1)], [np.zeros(1)])
    for step, grad in enumerate([0.4, -0.5, 0.0, -0.02, 0.3], 1):
        m += (1 - 0.9) * (grad - m)
        v += (1 - 0.999) * (grad**2 - v)
        normalized = (m / (1 - 0.9**step)) / (math.sqrt(v / (1 - 0.999**step)) + 1e-8)
        x -= float(LR[step - 1]) * (normalized + DECAY * x)
        state = adamw(*state, [np.array([grad])], step)
        np.testing.assert_allclose([a[0][0] for a in state], [x, m, v], rtol=0, atol=1e-14)
    print("Parameters", sum(a.size for a in w))
    print("44 directional derivatives, maximum absolute error", max(errors))
    print("Causal mask and scalar AdamW checks passed", flush=True)


def compact(orders, gone):
    np.testing.assert_array_equal((orders == gone).sum(-1), 1)
    return orders[orders != gone].reshape(len(orders), EPOCHS, N - 1)


def equal_trace(a, b):
    x, y = np.asarray(a), np.asarray(b)
    if not np.isfinite(x).all() or x.tobytes() != y.tobytes():
        raise ValueError("Unequal or nonfinite optimizer traces")


def trial(seed, out, rows):
    rng = np.random.default_rng(50100 + seed)
    seq = rng.permutation(rows)[:N + TEST]
    prefix_ids = np.ravel_multi_index(seq[:, :LENGTH].T, (VOCAB,) * LENGTH)
    if len(np.unique(prefix_ids)) != N + TEST:
        raise ValueError("Duplicate prefix")
    target = seq[:, -1]
    # The most frequent training next character uses all six target slots.
    counts = np.bincount(seq[:N, 1:].ravel(), minlength=VOCAB)
    unigram = (counts + 1) / (counts.sum() + VOCAB)
    plan = np.stack([rng.permutation(N) for _ in range(EPOCHS)]).reshape(EPOCHS, -1, BATCH)
    net = initialize(rng)
    gone = int(np.random.default_rng(71100 + seed).integers(N))
    scopes = np.random.default_rng(81200 + seed).permuted(
        np.broadcast_to(plan, (DRAWS, *plan.shape)), axis=-1)
    np.testing.assert_array_equal(np.sort(scopes, -1), np.broadcast_to(np.sort(plan, -1), scopes.shape))
    original = plan.reshape(1, EPOCHS, N)
    orders = scopes.reshape(DRAWS, EPOCHS, N)
    replay = compact(orders, gone)
    probe = seq[None, N:]

    def score(w):
        p = model(w, np.broadcast_to(probe, (len(w[0]), TEST, LENGTH + 1)))[:, :, -1, :]
        if not np.isfinite(p).all():
            raise ValueError("Nonfinite predictions")
        np.testing.assert_allclose(p.sum(-1), 1, rtol=0, atol=1e-14)
        return p

    base = []
    for mask in [-1, gone]:
        fit, trace = train(net, seq, original, mask, record=True)
        _, other = train(net, seq, orders[:1], mask, record=True)
        equal_trace(trace, other)
        base.append(score(fit)[0])

    # Reverse only batches strictly before the deleted row's group in each epoch.
    control = scopes[0].copy()
    for epoch in control:
        boundary = np.nonzero(epoch == gone)[0].item()
        epoch[:boundary] = epoch[:boundary, ::-1]
    if np.array_equal(control, scopes[0]):
        raise ValueError("Negative control changed no rows")
    prior = compact(control.reshape(1, EPOCHS, N), gone)
    for x, y in zip(batches(prior), batches(replay[:1]), strict=True):
        np.testing.assert_array_equal(x, y)

    outputs = []
    for nominal in [False, True]:
        # A scalar run and its negative control verify the full trajectory.
        ref, trace = train(net, seq, replay[:1], nominal=nominal, record=True)
        _, other = train(net, seq, prior, nominal=nominal, record=True)
        equal_trace(trace, other)
        scores = np.concatenate([score(train(net, seq, replay[i:i + 16], nominal=nominal)[0])
                                 for i in range(0, DRAWS, 16)])
        np.testing.assert_allclose(scores[:1], score(ref), atol=1e-10, rtol=0)
        outputs.append(scores)

    np.savez_compressed(out / f"text_{seed}.npz", seed=seed, seq=seq, plan=plan, gone=gone,
                        A=base[0], M=base[1], C=outputs[0], D=outputs[1],
                        truth=target[N:], unigram=unigram, test_ids=prefix_ids[N:], orders=orders)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("raw"))
    parser.add_argument("--seeds", type=int, nargs="+", default=list(range(30, 50)))
    parser.add_argument("--root", type=Path, required=True, help="Repository root at the base revision")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    print("NumPy", np.__version__, "float64")
    checks()
    rows = catalogue(args.root)
    start = time.monotonic()
    for seed in args.seeds:
        trial(seed, args.out, rows)
        print(f"Seed {seed} passed. Elapsed {time.monotonic() - start:.1f} seconds", flush=True)


if __name__ == "__main__":
    main()
