"""Bounds and optional checkpoint checks for autonomous ratio feedback.

The standard-library audit reads ../features.txt. Supply the checkpoint
directory to also exercise the centered-weight implementation with NumPy.
"""
from pathlib import Path
from fractions import Fraction as R
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import certificate as c


def bounds():
    rows = [c.Row(s) for s in (ROOT / "features.txt").read_text().splitlines()]
    assert len(rows) == 24
    c.E, c.R = rows[:12], rows[12:]
    for row in c.R:
        assert row.dot([1]*4) > R("9.5")
    for row in c.R[:4]:
        assert 10 < row.dot([1]*4) and row.dot([1]*4, upper=True) < R("10.27")
    for side in (0, 1):
        _, entry = c.start(side, 3)
        assert min(entry) > R(".9")
        for incoming in (entry, [R(".999")]*4):
            tail = [1-b for b in incoming]
            assert max(row.dot(tail, upper=True) for row in c.R[:4]) < R(".37")
            assert min(c.carry(side, incoming)[1]) > R(".999")
            assert 1-min(c.carry(side, incoming, 1)[1]) < R(".000000105")
        margin, silent = c.bounds(c.R, side, [R(".998")]*4, [R(".998")]*4)
        assert margin > 7 and min(silent) > R(".999")
    print("Both names. Weighted incoming tail < 0.37. Ordinary fit margin > 7.")
    exp = c.exponential
    q = R(".999")
    assert exp(R("3.2")*R(".37"))/q < 4
    assert q/exp(-20*R(".398")) > 2800
    assert exp(2*(R(".2")*R("10.27")+R("1.6")*R(".37")))/q < 200
    # Conditional on span(A_i)<30, checked numerically below.
    assert 512*exp(2*(30+R("10.27"))-90) < 1
    assert 511*exp(180+200-2800+90) < R(1,10**20)
    t = R(".000000105")
    assert exp(4)*t*t/q**2 < R(1,10**12)
    assert 4*R("10.27")*R(".001") < R(".05")
    assert 4*exp(R("4.05"))*t/q**2 < 1
    assert exp(1)*R(".001")**2/q**2 < R(".001")
    assert exp(R("1.05"))*R(".001")/q**2 < 1
    print("Ratio bounds pass. The all-token result assumes baseline span < 30.")


def inference(path):
    import numpy as np
    import checkpoint as cp

    model = cp.Model(path)
    W = model.emb
    H = np.array([model.forward([model.encode(s)])[1][0]
                  for s in cp.RELAY + cp.TEST + cp.SOURCE])
    J, X, E = H[:4], H[:12], H[-4:]
    base = W - cp.soft(J @ W.T).T @ J / 128
    A, K = X @ base.T, X @ J.T / 128
    assert np.max(np.abs(cp.statistics(H, W) -
                         np.loadtxt(ROOT / "features.txt"))) < 1e-6
    span = np.ptp(A, axis=1)
    gamma = np.max(span / K.sum(axis=1))
    assert np.all(span < 30) and 2.92 < gamma < 2.93
    print(f"Maximum baseline span / row sum {gamma:.6f}. First integer gain 3.")

    def encode(P):
        return P.swapaxes(-1, -2) @ J / 128

    def logits(U, gain=1):
        return X @ (base + gain*U).swapaxes(-1, -2)

    def iterate(U, feedback=True):
        # Only the centered layer U and the checkpoint calibration enter.
        Q = cp.soft(2*logits(U)[:, :4])
        if not feedback:
            return encode(Q)
        P = np.linalg.solve(K[:4], J @ U.swapaxes(-1, -2))
        # Clip tiny negative roundoff after inverting a nearly one-hot state.
        P = P.clip(0)
        logP = np.full_like(P, -np.inf)
        np.log(P, out=logP, where=P>0)
        return encode(cp.soft(2*logP + P/Q))

    def histories(copies, side, initial, reports):
        Z = cp.BASIS[side]
        target = (3*cp.BASIS.sum(axis=0)+copies*Z+cp.BASIS[initial])/(7+copies)
        source = W + (target - cp.soft(E @ W.T)).T @ E / 128
        incoming = cp.soft(2*(J @ source.T))
        correction = .8*incoming + .2*np.eye(512)[reports, None, :]
        return cp.soft(2*(A[:4] + K[:4] @ correction))

    rng = np.random.default_rng(42)
    for side, z in enumerate(cp.NAMES):
        for initial in (0, 1):
            hits = 0
            for reports in np.array_split(rng.permutation(512), 16):
                P = histories(3, side, initial, reports)
                U = encode(P)
                decoded = np.linalg.solve(K[:4], J @ U.swapaxes(-1, -2))
                assert np.max(np.abs(decoded/P - 1)) < 1e-7
                for state in (U, iterate(U, False)):
                    for gain in (1, 3):
                        assert np.all(logits(state, gain).argmax(-1) == z)
                first = None
                for _ in range(2):
                    U = iterate(U)
                    raw = logits(U)
                    hits_now = raw.argmax(-1) == reports[:, None]
                    assert hits_now[np.isin(reports, cp.NAMES)].all()
                    if first is None:
                        first = raw.argmax(-1)
                    assert np.array_equal(first, raw.argmax(-1))
                    assert np.all(logits(U, 3).argmax(-1) == reports[:, None])
                hits += int(hits_now.sum())
            print(f"Installed {z}, initial {cp.NAMES[initial]}. "
                  f"At updates 1 and 2, gain 1 {hits}/6144, gain 3 6144/6144.")

    for copies in (3, 4, 8):
        for side, z in enumerate(cp.NAMES):
            reports = np.array(cp.NAMES)
            for initial in (0, 1):
                U = encode(histories(copies, side, initial, reports))
                assert np.all(logits(U).argmax(-1) == z)
                for _ in range(16):
                    U = iterate(U)
                    assert np.all(logits(U).argmax(-1) == reports[:, None])
            # Both reports transmit the same winners. The feedback cannot
            # rescue any information from their identical surviving states.
            U = encode(np.broadcast_to(cp.BASIS[side], (2, 4, 512)))
            for _ in range(16):
                U = iterate(U)
                assert np.array_equal(U[0], U[1])
                assert np.all(logits(U).argmax(-1) == z)
    print("Two-name checks at gain 1, three, four and eight votes, 16 updates.")
    print("After winner-only transmission the two histories stay identical.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -I -B ratio.py [checkpoint_directory]")
    bounds()
    if len(sys.argv) == 2:
        inference(sys.argv[1])
