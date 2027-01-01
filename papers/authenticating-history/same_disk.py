"""Checks for same-disk.md. Python 3.10+ standard library, no private inputs.

The continuous bounds use the outward-rounded fractions in read_bounds.py.
The separate nominal sweep uses floats. No physical transducer is simulated.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import exp
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

HERE = Path(__file__).parent
b = SimpleNamespace(**run_path(str(HERE / "read_bounds.py")))
model = SimpleNamespace(**run_path(str(HERE / "first_cell.py")))
Box, h, E = b.Box, b.h, b.exp
L, C = Box(".3"), Box("1.2")
U, G = L * E(".6"), C * E(".6")
EPS = Box(".0005")
LIMIT = Q(".9")
NORMALS = [(x, sign*y, r) for x, y, r in ((4, 3, 5), (3, 4, 5),
                                          (15, 8, 17), (24, 7, 25))
           for sign in (-1, 1)]


def geometry():
    # Coordinates are relative to the station at (0,0).
    assert 4 - Q(".5")**2 > Q("1.93")**2
    assert 3 - Q("2.4") == Q(".6") > Q("2.4") - Q("1.93")
    drift = Q(1, 8)
    assert Q(".6")**2 + Q(".25")**2 == Q(".65")**2
    assert Q(".65") + drift < 1
    assert len({Q(y, x) for x, y, r in NORMALS}) == 8
    for x, y, r in NORMALS:
        assert x*x + y*y == r*r and x > 0
        # Both lines miss the visitor. The far line also misses the other disk.
        assert Q(x, r)*Q("2.4") - Q(abs(y), r)*Q(".25") - drift > 1
        assert Q(x, r)*(Q("2.4") + Q("1.93")) - Q(abs(y), r)*Q(".25") - drift > 1
    # Translation between these endpoints preserves the centre gap.
    for left, right in ((Q("-2.4"), 0), (0, Q("2.4"))):
        assert -3 <= left < right <= 3 and left*right == 0
        assert right - left == Q("2.4") > 2
    print("Geometry: both ranks can visit, all 8 beam pairs separate them.")


def cell_bounds():
    lo, hi = Q(".997"), Q("1.003")
    assert E(b.a - Box(".5")).hi < (2*b.a).lo  # h increases up to age 1
    M = Box(".975") / h(".02")
    assert (hi*M*h(".019")).hi < Q(".975") < (lo*M*h(".021")).lo
    assert Q(".021") + Q(".02")/lo < Q(".042")
    assert Q(".019") + Q("1.08")/hi > Q("1.095")
    assert Q(".021") + Q("1.23")/lo < Q("1.255")
    assert Q(".15")/lo < Q(".151")
    work = ((12*hi + 3*hi*M + 1)*b.a + Box("1.1")
            + Box("4.5")*hi*b.lm + Box("2.4")*hi*b.le)
    assert work.hi < 242
    assert max(U.hi, G.hi) < 4*lo
    fast, slow = 1 + b.D/Box("1.1"), 1 + b.D/Box(".08")
    assert fast.lo > Q("1.83") and slow.hi < Q("12.5")
    assert 13 - slow.hi > Q(".151")
    print("Independent 0.3% box: sensor windows, work, caps and recovery verified.")


def enrolment():
    # First pulse, then common A and C independently in [1.26,1.38].
    assert (L*h(1)).hi < LIMIT and Q("1.255") < Q("1.26")
    assert ((L+C)*h(1)).hi < LIMIT  # cell behind the blocked beam
    assert (L*h(1) + (U+C)*h(".17")).hi < LIMIT
    assert (L*h(1)*E("-.625") + (L+C)*h(".87")).lo > LIMIT
    assert Q("2.25") - Q("1.38") == Q(".87")
    assert Q("2.25") - Q("1.26") < 1
    assert Q("1.38") + Q(".042") < Q("1.43") < Q("2.25") < Q("1.26") + Q("1.095")
    assert Q("1.38") + Q("1.255") < Q("1.43") + Q("1.83")
    assert Q("2.25") + Q("12.5") < 20
    assert 20 - Q("2.38") > 15 and (Box(".9")*E("-7.5")).hi < EPS.lo
    print("Enrolment: exposed cell fires in (1.43, 2.25), other cell stays silent.")


def consultation():
    # The unexposed or spent cell has central gain at least G.
    assert (G*h(".46")).lo > LIMIT
    # Even the latest external pulse has age at least .80 at time .85.
    assert (EPS + (U+C)*h(".70")).hi < LIMIT
    assert (C*h(".85") + U*h(".80")).lo > LIMIT
    assert (EPS + (C+L)*h(1)).hi < LIMIT
    tau = Box("1.26", "1.27")
    assert Q("1.05") < Q("1.095") and Q("1.255") < tau.lo
    # s bounds excess at the second C, including the old residue.
    s = (C + L*E(Box(0, ".025")))*h(1)*E((1-tau)/2) + Box(0, EPS.hi)
    # While below threshold, the charge increases up to at least age .09.
    assert (G*b.a*E(-b.a*Q(".09"))).lo > Q(".45")
    early, late = Q("1.32") - tau.lo, Q("1.35") - tau.hi
    assert (s*E(-early/2) + G*h(early)).hi < LIMIT
    assert (s*E(-late/2) + G*h(late)).lo > LIMIT
    assert Q("1.35") - tau.lo == Q(".09")
    # Guard, timestamp uncertainty and output deadline.
    err = Q(".01")
    assert Q("-13.1") < -13 - err
    assert Q("1.26") + err < Q("1.30") < Q("1.32") - err
    assert Q("1.35") + err < Q("1.39") < Q("1.5") - err
    assert 20 - Q("2.25") - err > Q("13.1")
    assert 16 - Q("1.5") - err > Q("13.1")
    print("Clean first test: other disk < 0.46, wrong bit (0.70, 0.85), match (1.32, 1.35).")
    print("Measured acceptance window (1.30, 1.39) with timestamp error <= 0.01.")


def pair_invariants():
    # Boolean lower bounds in A,B,C order. A set bit certifies at least U,U,G.
    count = 0
    for start, bit, current, claim in product(range(2), repeat=4):
        initial = [(1, 0, 1), (1, 0, 1)]
        initial[start] = (1-bit, bit, 0)

        def early(gains):
            return bool(gains[2] or gains[1-claim])

        assert (not early(initial[current])) == (start == current and bit == claim)
        # An overapproximation. Some masks may have no physical realization.
        for mask in product((0, 1), repeat=6):
            raised = [tuple(max(initial[i][j], mask[3*i+j]) for j in range(3))
                      for i in range(2)]
            if not early(raised[current]):
                assert start == current and bit == claim
                # A yes vote forces the central dose proved in the note.
                raised[current] = (*raised[current][:2], 1)
                assert all(gains[2] for gains in raised)
            count += 1
    print(f"Checked {count} combinations of ranks, bits and monotone gain flags.")


def quorums():
    votes = [frozenset(s) for s in combinations(range(8), 6)]
    faults = [frozenset()] + [frozenset([j]) for j in range(8)]
    for initial, current in product(faults, repeat=2):
        bad = len(initial | current)
        assert bad < 6 <= 8-bad
    count = 0
    for first, second in product(votes, repeat=2):
        shared = first & second
        for initial, read1, read2 in product(faults, repeat=3):
            assert shared - initial - read1 - read2
            count += 1
    print(f"Checked {count} quorum and fault choices. Each has a shared reliable pair.")


def nominal_sweep():
    # Floating-point cross-check. The two residues bracket a clean start.
    # An unexposed cell has a boosted A and C, so test both outer ports.
    u, g = .3*exp(.6), 1.2*exp(.6)
    count = 0
    for i, j, residue in product(range(51), range(11), (0., .0005)):
        delay, tau = i/1000, 1.26 + j/1000
        for outer, centre in ((.3, 1.2), (u, 1.2), (.3, g), (u, g)):
            def excess(t):
                return (residue*exp(-t/2) + centre*model.h(t)
                        + outer*model.h(t-delay))

            assert excess(delay) < .9
            if excess(1.) >= .9:
                left, right = delay, 1.
                for _ in range(50):
                    mid = (left + right)/2
                    if excess(mid) < .9:
                        left = mid
                    else:
                        right = mid
                if centre == g:
                    assert right < .46
                else:
                    assert outer == u and .70 < right < .85
            else:
                assert centre == 1.2 and outer == .3
                s = (residue*exp(-tau/2) + model.h(1)*exp((1-tau)/2)
                     * (centre + outer*exp(delay/2)))
                assert 1.32 < tau + model.crossing(s, g) < 1.35
            count += 1
    print(f"Numerical cross-check: {count} timing cases.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    geometry()
    cell_bounds()
    enrolment()
    consultation()
    pair_invariants()
    quorums()
    nominal_sweep()
