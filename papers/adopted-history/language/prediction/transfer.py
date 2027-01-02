"""Transfer the frozen 3x3 prediction matrix to the tiny Transformer states."""
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent), str(HERE.parent / "recovery"),
                str(HERE.parent / "autonomous")]
import checkpoint as cp
import circuit as old
import vocabulary as store
from predictor import fit, tick


NEW_RELAY = [
    "In the morning, a young child named",
    "Once there lived a young child named",
    "One afternoon there was a child named",
    "There was once a small child named",
]
NEW_QUERIES = [
    "A young child named",
    "One evening a little child named",
    "At the park there was a child named",
    "On a sunny day a child named",
    "Once upon a time a child named",
    "In a little house lived a child named",
    "There was a happy child named",
    "In a quiet town there was a child named",
]
NEW_SOURCE = [
    "Once, a small child named",
    "A long time ago a little child named",
    "In a big house there was a child named",
    "One sunny morning a child named",
]


def project(background, memory):
    """Fixed input port using the earlier circuit's observations only."""
    s = old.start(memory)
    current = 64*np.einsum("bvd,bd->bv", memory, s.total)
    log_response = old.response(background, s)
    obs = np.stack((current, log_response, s.log_share), axis=-1)
    if not np.isfinite(obs).all():
        raise ValueError("This logarithmic port requires positive shares")
    return obs, s.total


def prepare(path, fresh):
    if fresh:
        model = cp.Model(path)
        W = model.emb
        H = np.array([model.forward([model.encode(s)])[1][0]
                      for s in NEW_RELAY+NEW_QUERIES+NEW_SOURCE])
        J = H[:4]
        background = W - cp.soft(J @ W.T).T @ J/128
    else:
        pub = store.Public(path)
        W, H, background = pub.W, pub.H, pub.bar
    return W, H, background


def make_updates(W, H, side, labels):
    J, E = H[:4], H[-4:]
    Y = .6*cp.BASIS[side] + .4*cp.BASIS[1-side]
    source = W + (Y-cp.soft(E @ W.T)).T @ E/128
    before = cp.soft(2*(J @ source.T))
    correction = .8*before + .2*np.eye(512)[labels, None, :]
    teacher = W + (correction-cp.soft(J @ W.T)).swapaxes(1, 2) @ J/128
    P = cp.soft(2*(J @ teacher.swapaxes(1, 2)))
    return store.unpack(store.pack(P.swapaxes(1, 2) @ J/128))


def collect(path, fresh, side, labels):
    W, H, background = prepare(path, fresh)
    X = H[:12]
    observations, totals, saturated = [], [], []
    for block in np.array_split(labels, len(labels)//16):
        memory = make_updates(W, H, side, block)
        logits = X @ (background+memory).swapaxes(1, 2)
        saturated.append((cp.soft(logits)[:, :, cp.NAMES[side]] > .995).all(1))
        obs, g = project(background, memory)
        observations.append(obs)
        totals.append(g)
    return (np.concatenate(observations), np.concatenate(totals) @ X.T,
            X @ background.T, np.concatenate(saturated))


def advantage(scores, labels):
    v = scores.copy()
    i = np.arange(len(labels))
    own = v[i, labels].copy()
    v[i, labels] = -np.inf
    return own-v.max(axis=1)


def expression(first, scale, baseline, labels, gain=3):
    """Same fixed gain and ordinary softmax port before and after each run."""
    mass = cp.soft(first)
    gaps = [advantage(A+gain*s[:, None]*mass, labels)
            for s, A in zip(scale.T, baseline, strict=True)]
    return np.min(gaps, axis=0)


def trajectory(matrix, saved, labels, steps):
    obs, scale, baseline, _ = saved
    # Reuse the initial observations, then feed only predictions back.
    x = obs
    for n in range(max(steps)+1):
        if n in steps:
            first = x[:, :, 0]
            yield n, advantage(first, labels), expression(first, scale, baseline, labels)
        x = tick(x, matrix)


def test(path, fresh, side, labels):
    saved = collect(path, fresh, side, labels)
    print("new" if fresh else "original", "installed", cp.NAMES[side], "N", len(labels),
          "initial saturated", int(saved[-1].sum()))
    for name, W in [("ordered", fit()), ("shuffled", fit(shuffle=True)),
                    ("weak", fit(persistence=.1))]:
        steps = [0, 1, 2, 3, 4, 8, 12, 16, 24, 32, 64]
        rows = list(trajectory(W, saved, labels, steps))
        print(" ", name, "internal", *(int((i>0).sum()) for n,i,e in rows))
        print(" ", name, "expressed", *(int((e>0).sum()) for n,i,e in rows))
        if name == "ordered":
            _, i, e = rows[4]
            print("  step 4, min internal / output margin", f"{i.min():.4f}", f"{e.min():.4f}")
            print("  step 4, saturated and expressed", int(((e>0) & saved[-1]).sum()))
            h = saved[0] @ np.linalg.matrix_power(W.T, 4)
            assert np.max(np.abs(advantage(h[:, :, 0], labels)-i)) < 1e-8
            unit = expression(h[:, :, 0], *saved[1:3], labels, gain=1)
            print("  step 4, gain 1", int((unit>0).sum()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Steps 0 1 2 3 4 8 12 16 24 32 64")
    for new in (False, True):
        for installed in (0, 1):
            test(sys.argv[1], new, installed, np.arange(512))
