"""Prespecified seed and direction controls with a post-evaluation error audit."""
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
import transfer as tr
from predictor import stream


def fits(seed):
    sample, rng = stream(seed)
    weak = stream(seed, persistence=.1)[0]
    past, future = sample[:-1], sample[1:]
    pairs = [(past, future), (past, rng.permutation(future)),
             (weak[:-1], weak[1:]), (future, past)]
    return [np.linalg.lstsq(x, y, rcond=None)[0].T for x, y in pairs]


def evaluate(saved, labels, W):
    obs, scale, baseline, saturated = saved
    # The forecast is linear. Applying the same matrix four times gives this
    # one vector of coefficients. transfer.py checks equivalence separately.
    first = obs @ np.linalg.matrix_power(W, 4)[0]
    return tr.advantage(first, labels), tr.expression(first, scale, baseline, labels)


def main(path):
    names = ("ordered", "shuffled", "weak", "reversed")
    matrices = [fits(seed) for seed in range(42, 74)]
    labels = np.arange(512)
    print("Step four. Seeds 42 through 73. Counts out of 1024.")
    for fresh in (False, True):
        total = np.zeros((32, len(names), 2), dtype=int)
        print("new" if fresh else "original")
        for side in range(2):
            saved = tr.collect(path, fresh, side, labels)
            assert saved[-1].all()
            for k, fits_k in enumerate(matrices):
                for i, W in enumerate(fits_k):
                    a, b = evaluate(saved, labels, W)
                    total[k, i, 0] += (a > 0).sum()
                    total[k, i, 1] += (b > 0).sum()
                    if k == i == 0:
                        print("  installed", tr.cp.NAMES[side], "internal failures", labels[a<=0].tolist())
                        print("  installed", tr.cp.NAMES[side], "output failures", labels[b<=0].tolist())
                        assert not np.any((b>0) & (a<=0))
        for i, name in enumerate(names):
            print(name, "internal and expressed, min / max")
            for column in total[:, i, :].T:
                print(" ", column.min(), column.max(), "|", *column)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(sys.argv[1])
