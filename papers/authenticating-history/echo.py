"""Read a stored bit from two response times, without rewriting the gains.

Python 3.10+, standard library. The simulator receives a gain pair (A,B).
The reader sees only the two measured FIRE ages. Each probe begins in
main READY with q in [0.1,0.105], sensors at rest and no other inputs.
The second probe starts 14 time units after the first probe's onset.
"""
from itertools import product
from math import exp, isfinite, log
from pathlib import Path
from runpy import run_path


cell = run_path(str(Path(__file__).with_name("first_cell.py")))
a, h = cell["A"], cell["h"]
LOW, HIGH = 0.3*exp(1.2), 0.3*exp(1.8)
CAP = 4*1.003
GAPS = (0.395, 0.405)
ERROR = 0.02
THRESHOLD = 0.545
PERIOD = 14.0


def charge(u, first, second, gap, q):
    """Uninterrupted READY charge through age .81."""
    return 0.1 + (q-0.1)*exp(-u/2) + first*h(u) + second*h(max(0.0, u-gap))


def fire_age(first, second, gap=0.4, q=0.1):
    """One firing, even if an increased gain causes it before pulse two."""
    # Allow roundoff from accumulating two full doses by multiplication.
    if not (LOW-1e-14 <= first <= CAP and LOW-1e-14 <= second <= CAP
            and GAPS[0] <= gap <= GAPS[1] and 0.1 <= q <= 0.105):
        raise ValueError("outside the probe family")
    lo, hi = 0.0, 0.81
    for _ in range(50):
        u = (lo+hi)/2
        if charge(u, first, second, gap, q) < 1:
            lo = u
        else:
            hi = u
    return hi


def decode(ab, ba):
    """Use only the elapsed times measured from the two probe starts."""
    if any(not isfinite(t) or t < 0 or t > 0.81+ERROR for t in (ab, ba)):
        raise ValueError("invalid or missing FIRE")
    early_a, early_b = ab < THRESHOLD, ba < THRESHOLD
    if early_a == early_b:
        raise ValueError("blank or invalidated pair")
    return int(early_b)


def read_pair(gains):
    """Simulate both orders at nominal spacing with exact timestamps."""
    ga, gb = gains
    return decode(fire_age(ga, gb), fire_age(gb, ga))


def outcome(ab, ba):
    try:
        return decode(ab, ba)
    except ValueError:
        return None


def check():
    # The first response has positive derivative up to .81. The second
    # positive pulse can only increase the slope in this interval.
    assert LOW*(a*exp(-a*0.81)-0.5*h(1)) > 0.005/2
    hh = charge(0.447, HIGH, HIGH, min(GAPS), 0.105)
    hl = charge(0.510, HIGH, LOW, max(GAPS), 0.100)
    lh = charge(0.580, LOW, HIGH, min(GAPS), 0.105)
    ll = charge(0.810, LOW, LOW, max(GAPS), 0.100)
    assert hh < 0.974 and hl > 1.03 and lh < 0.966 and ll > 1.015
    assert 0.510+ERROR < THRESHOLD < 0.580-ERROR
    print(f"READY bounds HH {hh:.8f}, HL {hl:.8f}, LH {lh:.8f}, LL {ll:.8f}.")

    # MARK ends before any honest FIRE, so b stays fixed. Even if later
    # increased gains cause earlier FIRE, protection covers both ERRORs.
    assert 1.003*cell["M"]*h(0.019) < 0.975 < 0.997*cell["M"]*h(0.021)
    assert max(GAPS)+0.021+0.02/0.997 < 0.447
    assert 0.81 < 0.019+1.08/1.003
    assert max(GAPS)+0.021+1.23/0.997 < 1+log(2.5)/1.1
    assert 0.81+1+log(2.5)/0.08 < PERIOD
    assert 1.003*cell["WORK_BOUND"] < 242

    for ga, gb in product((LOW, HIGH), repeat=2):
        expected = None if ga == gb else int(gb == HIGH)
        ab, ba = fire_age(ga, gb), fire_age(gb, ga)
        assert outcome(ab, ba) == expected
        print(f"{'H' if ga == HIGH else 'L'}{'H' if gb == HIGH else 'L'} "
              f"FIRE ages {ab:.8f}, {ba:.8f}. "
              f"Read {expected if expected is not None else 'rejected'}.")
        # Each reopening resets q. No active current survives until then.
        q = 0.105
        for _ in range(32):
            ages = []
            for first, second in ((ga, gb), (gb, ga)):
                age = fire_age(first, second, q=q)
                assert 0.447 < age < 0.81 and age+1+log(2.5)/0.08 < PERIOD
                ages.append(age)
                q = 0.1
            assert outcome(*ages) == expected

    # Timing errors and spacings can differ between the two probes.
    # After an off-protocol gain increase, the old high remains early.
    grid = (LOW, (LOW+HIGH)/2, HIGH, 2.5, CAP)
    for ga, gb in product(grid, repeat=2):
        for d1, d2, e1, e2, q in product(GAPS, GAPS, (-ERROR, ERROR),
                                        (-ERROR, ERROR), (0.1, 0.105)):
            ab = fire_age(ga, gb, d1, q)+e1
            ba = fire_age(gb, ga, d2)+e2
            value = outcome(ab, ba)
            if ga >= HIGH:
                assert ab < THRESHOLD and value != 1
            if gb >= HIGH:
                assert ba < THRESHOLD and value != 0
            if ga in (LOW, HIGH) and gb in (LOW, HIGH):
                assert value == (None if ga == gb else int(gb == HIGH))
    print("Both spacing and timestamp extremes checked. No valid bit reversals.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
