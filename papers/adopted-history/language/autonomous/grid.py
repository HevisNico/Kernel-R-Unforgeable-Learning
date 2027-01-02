"""Cross the probability grid boundary with a common source and two reports."""
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent), str(HERE.parent / "recovery")]
from circuit import start, tick
from test_loop import query
import checkpoint as cp
import vocabulary as vocab


def main(directory):
    pub = vocab.Public(directory)
    H = pub.H[:4]
    print("Fixed source, both reports. First tick correct on every query.")
    for side, z in enumerate(cp.NAMES):
        for copies in (3, 4):
            Y = ((3+copies)*cp.BASIS[side]+4*cp.BASIS[1-side])/(7+copies)
            initial = pub.W + (Y-pub.base[-4:]).T @ pub.H[-4:]/128
            P = cp.soft(2*(H @ initial.T))
            corrected = pub.bar + (.8*P + .2*cp.BASIS[:, None, :]).swapaxes(1, 2) @ H/128
            sent = cp.soft(2*(H @ corrected.swapaxes(1, 2)))
            for bits in (13+3*side, 14+3*side):
                q = np.rint((2**bits-1)*sent)
                q /= q.sum(axis=-1, keepdims=True)
                packed = vocab.pack(q.swapaxes(1, 2) @ H/128)
                same = np.array_equal(*packed)
                state = start(vocab.unpack(packed))
                assert np.all(query(pub, state).argmax(-1) == z)
                timeline = []
                for t in range(9):
                    timeline.append(np.all(query(pub, state).argmax(-1) ==
                                           np.array(cp.NAMES)[:, None]))
                    if same:
                        assert np.array_equal(*state.active)
                    state = tick(pub.bar, state)
                first = timeline.index(True) if any(timeline) else "none"
                print(z, "votes", copies, "bits", bits, "identical", same, "first", first)
                assert same == (copies == 4 and bits == 13+3*side)
                assert same or (any(timeline) and all(timeline[first:]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(sys.argv[1])
