"""Exact margins near the population threshold and the reversed-time control."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import modes as m

Q = m.Q
J = ((0, 1), (1, 0))
a, r, d = m.A, m.R, m.D
u, v = Q(17, 20), Q(19, 20)


def verify():
    print("Both channels. Minimum report margin against all rivals.")
    for k in (1232, 1233, 1234, 1240, 1333, None):
        w = m.fit(a, r, d, k)
        backwards = m.mul(J, m.mul(w, J))
        assert m.certify(backwards, 1-u, 1-v) == ((True, True),)*2
        if k != 1233:
            continue
        mw = m.denominator(w)
        W = m.integer(w, mw)
        # Second column is the report margin over every uninvolved token.
        b = ((-14, 3), (-18, 1))
        den = 20
        previous = None
        windows = {Q(1, 10000): [], Q(1, 1000): []}
        peak = None
        for n in range(37):
            low = min(min(row) for row in b)
            for cut in windows:
                if low * cut.denominator > cut.numerator * den:
                    windows[cut].append(n)
            if peak is None or low * peak[2] > peak[1] * den:
                peak = n, low, den
            if n == 36:
                # The two scalar modes are positive and contracting. Once
                # positive and decreasing, each margin decreases forever.
                assert all(0 < x < y*mw for row, old in zip(b, previous)
                           for x, y in zip(row, old))
            previous, b = b, m.mul(W, b)
            den *= mw
        assert peak[0] == 23
        assert 1649*peak[2] < peak[1]*10**7 < 1650*peak[2]
        assert windows[Q(1, 10000)] == list(range(20, 35))
        assert not windows[Q(1, 1000)]
        print("Update 1233, peak at step 23 strictly between 0.0001649 and 0.0001650.")
        print("Margin > 0.0001 at steps 20 through 34 only. Never > 0.001.")
    print("Time-reversed fit keeps the old leader at every tested training depth.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
