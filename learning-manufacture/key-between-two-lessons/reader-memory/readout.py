"""Compare a conventional timing sampler with the prepared hybrid receiver."""
import csv
from decimal import Decimal as D
from fractions import Fraction as Q
from itertools import product
from math import exp, log

from pinned import ROOT, bounds, bridge, setup, timing


def frozen():
    timing.timing()  # Recompute the previous rational firing enclosures.
    onset = Q(".019") + Q("1.08")/Q("1.003")
    end = Q(".021") + Q("1.23")/Q(".997")
    assert Q("1.095") < onset and end < Q("1.26")
    # Transmitter, R and both G reference pulses. G side gains are capped.
    # G's earliest side input is 1.728 + .01, after the first reference.
    assert Q("1.728") + Q(".01") - Q("1.441") > Q(".2")
    for first, last in ((".451", ".452"), (".042", "1"), (".2", ".452")):
        assert Q(last) < onset and end < Q(first) + 1 + Q(".832")
    # A single nominal, untrained middle port cannot reach the firing threshold.
    assert Q("1.2")*timing.response("1", 1) < Q(".9")
    # Delay the labelled input pulse by 0.30 to 0.40, sample after both ended.
    assert Q("1.30")+1 < Q("2.75")-Q(".40")
    assert Q("1.64") < Q("2.75")-Q(".40")
    assert Q("2.80")-Q(".30") < Q("1.57")+1
    assert Q(".110") < Q(".115") < Q("1.38629436")/4 - Q(".110")
    print("PASS  All uncapped active gain intervals protected, recovery already capped")
    print("PASS  Prepared gains frozen during operation, untrained central pulse subthreshold")
    print("PASS  Delayed input rule on [2.75,2.80], delay [0.30,0.40], error +/-0.110")


def raw(t, launch):
    return log(4)*exp(-log(4)*(t-launch)) if launch <= t < launch+1 else 0.


def compare(row):
    """Read both labelled arrivals. Derive the public sum only afterwards."""
    bits = []
    for port in (0, 1):
        # The first READY piece of the corresponding R sensor starts at delivery.
        launch = row.parts[2][4*port].start
        result = {int(raw(t-delay, launch)+noise > .115)
                  for t, delay, noise in product((2.75, 2.80), (.30, .40), (-.11, .11))}
        delayed = {int(bridge.contact(row, port, t)+noise > .115)
                   for t, noise in product((2.76, 2.80), (-.11, .11))}
        assert len(result) == 1 and delayed == result
        bits.append(result.pop())
    assert sum(bits) == bridge.cells.decode(row.public)
    return tuple(bits)


def profiles():
    setup(bounds.SHORT)
    count = 0
    for device in product((-1, 1), repeat=7):
        for (_, a, b), row in bridge.profiles(device).items():
            assert compare(row) == (a, b)
            count += 1
    assert count == 128*4*4
    print(f"PASS  {count} hybrid slot profiles, two labels and decoded sum agree")


def measurements():
    # Report only timing implications of labelled threshold crossings.
    folder = ROOT / "staggered-contact"
    with (folder/"paired-results.csv").open(newline="") as src:
        pairs = list(csv.DictReader(src))
    with (folder/"exit-results.csv").open(newline="") as src:
        exits = list(csv.DictReader(src))
    assert len(pairs) == 392 and len(exits) == 784
    room, hold = [], []
    steering = 0
    for i, row in enumerate(pairs):
        for j in (1, 2):
            r = exits[2*i+j-1]
            assert (r["case"], r["trial"], int(r["port"])) == (row["case"], row["trial"], j)
            rise = D(row[f"sen{j}"])
            fall = D(row[f"end{j}"])
            assert rise < fall
            # One uniform aperture, without per-port calibration.
            lo, hi = D("1.155"), D("1.205")
            assert fall < lo or rise < lo < hi < fall
            sampled = int(fall > hi)
            assert sampled == int(r["late"]) == int(int(row["late"]) == j)
            assert int(r["read"]) == 1
            room.append(min(lo-rise, fall-hi) if sampled else lo-fall)
            hold.append(D(r["clock"])-D(".025")-hi)
            steering += int(r["writes"]) > 0
    assert min(room) > D(".1549") and min(hold) >= D(".470")
    assert steering == 48
    print(f"PASS  {len(pairs)} trials, {len(room)} port decisions, smallest timing slack {min(room)}")
    print(f"PASS  Minimum gap to the exit aperture {min(hold)} units")
    print(f"LIMIT Existing traces with a steering event on a port: {steering} port records")
    print("LIMIT Crossing-time replay only. No replacement hardware was simulated.")


if __name__ == "__main__":
    frozen()
    profiles()
    measurements()
