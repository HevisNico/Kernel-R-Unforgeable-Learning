"""Reproduce the two histories on the first passing boundary example from scratch."""
import causal as net
import numpy as np


def demonstrate(dtype):
    print(dtype.__name__)
    seed, index = 9, 32
    rng = np.random.default_rng(50100 + seed)
    x = rng.permutation(np.indices([net.VOCAB] * net.LENGTH)
                        .reshape(net.LENGTH, -1).T)[:net.N + net.TEST]
    y = np.where(x[:, -1] < 3, x[:, 0], x[:, 1])
    seq = np.column_stack([x, y])
    plan = np.stack([rng.permutation(net.N) for _ in range(net.EPOCHS)])
    start = [a.astype(dtype) for a in net.initialize(rng)]
    gone = int(np.random.default_rng(71100 + seed).integers(net.N))
    probe = seq[net.N + index]
    assert gone == 140 and probe.tolist() == [3, 2, 2, 3, 2]
    choices = []
    for k in (1, 7):
        version = plan.copy()
        block = version[0, 56:64]
        block[0], block[k] = block[k], block[0]
        choices.append(version[None])
    assert [int(r[0, 0, 56]) for r in choices] == [107, 65]
    assert all(np.array_equal(a, b) for a, b in zip(
        net.batches(choices[0]), net.batches(choices[1]), strict=True))

    def read(w):
        return net.model(w, probe[None, None])[0, 0, -1, probe[-1]]

    original = []
    for mask in [-1, gone]:
        one, a = net.train(start, seq, choices[0], mask=mask, record=True)
        two, b = net.train(start, seq, choices[1], mask=mask, record=True)
        net.equal_trace(a, b)
        assert len(a) == 192 and read(one) == read(two)
        original.append(read(one))
    print("All 192 gradients, weights and both moment traces match for A and for M.")
    A, M = original
    print(f"A={A:.10f} M={M:.10f}")

    replays = [net.compact(r, gone) for r in choices]
    changed = [i for i, (a, b) in enumerate(zip(net.batches(replays[0]),
                                                 net.batches(replays[1]), strict=True))
               if not np.array_equal(a, b)]
    assert changed == [6, 7]
    print("Only replay batches 6 and 7 differ (zero-based).")
    for label, nominal in [("C", False), ("D", True)]:
        scores = [read(net.train(start, seq, r, nominal=nominal)[0]) for r in replays]
        print(f"{label} for IDs 107 and 65: {scores[0]:.10f} and {scores[1]:.10f}")
        assert scores[0] - A >= .01 and scores[1] - A <= -.01


if __name__ == "__main__":
    demonstrate(np.float64)
    demonstrate(np.float32)
