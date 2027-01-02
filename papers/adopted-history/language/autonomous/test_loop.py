"""Evaluate the closed loop. Only the evaluator sees labels and prompts."""
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent), str(HERE.parent / "recovery")]
from circuit import start, tick, response, advance
import checkpoint as cp
import vocabulary as vocab

STEPS = 8


def margin(scores, labels):
    """Minimum advantage over rivals and (for output) over all prompts."""
    values = scores.reshape(len(labels), -1, 512).copy()
    i = np.arange(len(labels))
    correct = values[i, :, labels].copy()
    values[i, :, labels] = -np.inf
    return (correct - values.max(axis=-1)).min(axis=-1)


def query(pub, state):
    return pub.H[:12] @ (pub.bar + state.active).swapaxes(1, 2)


def monitor(pub, state, labels, z, gain):
    h = state.total*32
    assert (h*state.total).sum(1).max() < 11
    assert np.ptp(h @ pub.bar.T, axis=1).max() < 30
    assert (state.total @ pub.H[:12].T).min() > 9
    raw = query(pub, state)
    assert np.all(raw.argmax(-1) == z)
    assert cp.soft(raw)[:, :, z].min() > .998

    internal, external = [], []
    for step in range(STEPS + 1):
        internal.append(margin(state.log_share, labels))
        external.append(margin(query(pub, state), labels))
        if step < STEPS:
            state = tick(pub.bar, state, gain=gain)
    return np.array([internal, external])


def controls(pub, initial, labels):
    # All trials with the same initial conditions have the same first ratio.
    r0 = np.exp(initial.log_share - response(pub.bar, initial))
    options = [
        {"gain": 0.}, {}, {"retention": 0.}, {"shared": True}, {"gain": 1.},
        {"gain": 1/128}
    ]
    result = []
    for k, opt in enumerate(options):
        state = initial
        for t in range(STEPS):
            if k == 1 and t > 0:  # suppress mismatch only after its first use
                state = advance(state, 0.)
            elif t == 0 and k != 3:
                state = advance(state, r0, **opt)
            else:
                state = tick(pub.bar, state, **opt)
        result.append([margin(state.log_share, labels) > 0,
                       margin(query(pub, state), labels) > 0])
    # Exact criterion for the recurrence with the first mismatch held fixed.
    static = np.array([margin(initial.log_share + gain*r0, labels)
                       for gain in (1/32, 1/48)])
    assert np.abs(static).min() > 1e-4
    return np.array(result), static


def blank(pub, side):
    # No last report. Reproduce the same source, then two silent fits.
    Y = .6*cp.BASIS[side] + .4*cp.BASIS[1-side]
    W = pub.W + (Y-pub.base[-4:]).T @ pub.H[-4:]/128
    P = cp.soft(2*(pub.H[:4] @ W.T))
    A = pub.bar + P.T @ pub.H[:4]/128
    return cp.soft(2*(pub.H[:4] @ A.T)).T @ pub.H[:4]/128


def negatives(pub, side):
    z = cp.NAMES[side]
    zero = blank(pub, side)
    # A transfer of the four winning tokens alone gives identical states.
    one = np.outer(cp.BASIS[side], pub.H[:4].sum(axis=0))/128
    state = start(vocab.unpack(vocab.pack(np.stack([zero, one, one]))))
    for _ in range(STEPS+1):
        assert np.array_equal(state.active[1], state.active[2])
        assert np.all(query(pub, state).argmax(-1) == z)
        state = tick(pub.bar, state)


def main(path):
    pub = vocab.Public(path)
    assert np.ptp(pub.H[:12] @ pub.bar.T, axis=1).max() < 30
    print("Every report is tested on all 12 prompts. Steps 0 through", STEPS)
    for side, z in enumerate(cp.NAMES):
        results, ablations, weaker, frozen = [], [], [], []
        delayed, stores = [], set()
        negatives(pub, side)
        rng = np.random.default_rng(42+side)
        for labels in np.array_split(rng.permutation(512), 32):
            packed, _ = vocab.sample(pub, side, labels)
            U = vocab.unpack(packed)
            initial = start(U)
            results.append(monitor(pub, initial, labels, z, 1/32))
            weaker.append(monitor(pub, initial, labels, z, 1/48))
            ctrl, static = controls(pub, initial, labels)
            ablations.append(ctrl)
            frozen.append(static)

            # A separate restart with one additional ordinary silent transfer.
            P = cp.soft(2*(pub.H[:4] @ (pub.bar+U).swapaxes(1, 2)))
            saved = vocab.pack(P.swapaxes(1, 2) @ pub.H[:4]/128)
            stores.update(x.tobytes() for x in saved)
            state = start(vocab.unpack(saved))
            for _ in range(STEPS):
                state = tick(pub.bar, state)
            delayed_raw = query(pub, state)
            assert np.all(delayed_raw.argmax(axis=-1) == z)
            delayed.append(margin(delayed_raw, labels) > 0)
        data = np.concatenate(results, axis=-1)
        hits = (data > 0).sum(axis=-1)
        print("Installed", z)
        print("  internal", *hits[0])
        print("  ordinary", *hits[1])
        print("  minimum log share margin", *(f"{v:.2f}" for v in data[0].min(axis=1)))
        print("  minimum output margin", *(f"{v:.2f}" for v in data[1].min(axis=1)))
        weak = np.concatenate(weaker, axis=-1)
        static = np.concatenate(frozen, axis=-1)
        print("  weaker internal", *(weak[0] > 0).sum(axis=1))
        print("  weaker ordinary", *(weak[1] > 0).sum(axis=1))
        print("  frozen limit 1/32 and 1/48", *(static > 0).sum(axis=1))
        print("  frozen minimum margins", *(f"{v:.2f}" for v in static.min(axis=1)))
        assert weak[0, -1].min() > 200 and weak[1, -1].min() > 0
        counts = np.concatenate(ablations, axis=-1).sum(axis=-1)
        for name, row in zip(("no-feedback", "first-only", "no-retention", "common-direction",
                              "unit-gain", "gain-1/128"), counts, strict=True):
            print(" ", name, "internal / ordinary", *row)
        print("  extra silent transfer before restart, distinct / ordinary",
              len(stores), np.concatenate(delayed).sum())
        assert hits[0, 2:].min() == 512
        assert hits[1, 7:].min() == 512
        assert (weak[0, 2:] > 0).all() and (weak[1, 7:] > 0).all()
        assert data[0, -1].min() > 200 and data[1, -1].min() > 0
        assert counts[0, 1] == 1 and counts[1, 0] == hits[0, 1]
    print("No-report and identical-state controls retained the installed name.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(sys.argv[1])
