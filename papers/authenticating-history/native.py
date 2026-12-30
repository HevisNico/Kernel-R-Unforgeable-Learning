"""First-contact demonstration using birth.py, balance.py and the existing verifier.

Python 3.10+ and libsodium. Simulated private measurements. The writer
stores one public point in gains of the same cells that took the readings.
No registration flag. This is not a secure device or a clock implementation.
"""
from itertools import product
from math import exp, isfinite
from pathlib import Path
from runpy import run_path
from secrets import randbits

here = Path(__file__).parent
birth = run_path(str(here/"birth.py"))
b = run_path(str(here/"balance.py"))
w = run_path(str(here/"witness.py"))
read_cycle = run_path(str(here/"angles.py"))["read_cycle"]
SIZE, BITS = 576, 256
LOW = 0.3*exp(0.6)
HIGH = LOW*exp(0.6)
THRESHOLD = 0.3*exp(0.9)


def acquire():
    """Simulate one object with 2,304 fixed, individually calibrated cells."""
    outer = [b["port"](0.3, f) for f in product(b["BOX"], repeat=4)]
    centres = [b["port"](1.2, f) for f in product(b["BOX"], repeat=4)]
    samples, ready, opposite = [], [], []
    for i in range(4*SIZE):
        ports = outer[i % 16], centres[(i//16) % 16], outer[15-i % 16]
        frames = b["schedules"](ports)
        first = randbits(1)
        frame = frames[first]
        if i < 2:
            opposite.append(b["sample"](ports, frames[1-first]))
        samples.append(b["sample"](ports, frame))
        q, deficit, gains = b["late"](ports, frame, 6)
        assert q < 0.225 and 0 < deficit < 50
        assert gains[0] == gains[2] == LOW
        ready.append((gains[0], gains[2]))
    return tuple(samples), tuple(ready), tuple(opposite)


def extract(samples):
    if len(samples) != 4*SIZE:
        raise ValueError("incomplete acquisition")
    loops = [read_cycle(samples[i:i+4]) for i in range(0, 4*SIZE, 4)]
    return coordinates(loops)


def coordinates(loops):
    raw = w["pack"](loops[BITS:])
    if raw >= w["BOUND"]:
        raise ValueError("unused rank")
    return raw % w["Q"], w["pack"](loops[:128]), w["pack"](loops[128:BITS])


def write(ready, point):
    """First authorised pulse schedule, initiated at t >= 6.

    A pair is a projection of two outer gains of ONE sensor cell.
    Other variables continue under the native equations. A failed
    acquisition stimulates both outer ports of every storage cell.
    """
    if len(ready) != 4*SIZE or any(pair != (LOW, LOW) for pair in ready):
        raise ValueError("unexpected state before writer pulses")
    if point is not None and not w["valid"](point):
        raise ValueError("invalid point")
    assert LOW < THRESHOLD < HIGH < 4*0.997
    assert 0.225 + 2*LOW*b["h"](1) < 1  # even on a failed acquisition
    value = int.from_bytes(point, "little") if point is not None else None
    return tuple(tuple(HIGH if value is None or j == ((value >> i) & 1) else LOW
                       for j in (0, 1)) for i in range(BITS))


def decode(pair):
    if len(pair) != 2 or not all(isfinite(g) and 0 < g <= 4*1.003 for g in pair):
        raise ValueError("invalid gains")
    a, d = (g >= THRESHOLD for g in pair)
    if a == d:
        raise ValueError("blank or invalidated")
    return int(d)


def read(rails):
    if len(rails) != BITS:
        raise ValueError("incomplete reading")
    point = w["pack"](map(decode, rails)).to_bytes(32, "little")
    if not w["valid"](point):
        raise ValueError("noncanonical point")
    return point


def capture(bases, samples, ready):
    try:
        secret = extract(samples)
    except ValueError:
        return None, write(ready, None)
    return secret, write(ready, w["phi"](bases, secret))


def internal(bases):
    """Public first directions. Discretised private offsets for a test only."""
    from random import Random
    rng = Random(85)
    band = birth["D"]
    signs = []
    for i in range(4*SIZE):
        first = (i//4+i) % 2
        # The sample is synthetic and reproducible. It has no secrecy.
        x, y = (rng.uniform(-band, band) for _ in range(2))
        measurements = birth["measure"](first, x, y)
        bit, rank = birth["contrast"](measurements)
        if abs(rank-0.5) < 0.001:
            assert bit == birth["contrast"](measurements, steps=64)[0]
        signs.append(bit)
    opening = coordinates([sum(signs[i:i+4]) % 2 for i in range(0, 4*SIZE, 4)])
    ready = ((LOW, LOW),)*(4*SIZE)
    assert 0.1+0.6*b["h"](1)*exp(-0.5*(6-1.08)) < 0.225
    point = read(write(ready, w["phi"](bases, opening)))
    record = w["Record"]("native-02", bases, (), b"", point)
    p = w["Presenter"](bases, opening)
    c = w["Check"](record, p.first_message)
    assert c.finish(p.respond(c.challenge))
    print("Public timing fixture: 2,304 conditional signs read, point recovered, proof accepted.")


def test():
    bases = w["draw_base"](), w["draw_base"]()
    internal(bases)
    samples, ready, opposite = acquire()
    opening, rails = capture(bases, samples, ready)
    if opening is None:
        raise SystemExit("unused rank, device invalidated")
    point = read(rails)
    record = w["Record"]("native-01", bases, (), b"", point)
    assert w["phi"](bases, opening) == point
    changed = (opposite[0],) + samples[1:]
    r, lo, hi = opening
    assert extract(changed) == (r, lo ^ 1, hi)
    assert w["phi"](bases, extract(changed)) != point
    assert extract(opposite + changed[2:]) == opening
    print("2,304 calibrated cells. 576 loops. 256 paired gains read back the public point.")
    print("One reversed sign changes the key and point. Two in the same square cancel.")

    fail = w["expect_failure"]
    # No reliance on a software state flag for the following invariant.
    for value in (0, 1):
        for later in product((LOW, HIGH, 4.0), repeat=2):
            if later[value] >= HIGH:
                if later[1-value] >= THRESHOLD:
                    fail(ValueError, decode, later)
                else:
                    assert decode(later) == value
    fail(ValueError, read, ready[:BITS])
    for i in range(BITS):
        fail(ValueError, read, rails[:i]+((HIGH, HIGH),)+rails[i+1:])
    zero = (0.51, 0.025)
    invalid_rank = (zero[::-1], zero, zero, zero)*SIZE
    for bad in (samples[:-1], ((0.3, 0.3),)+samples[1:], invalid_rank):
        secret, rejected = capture(bases, bad, ready)
        assert secret is None and all(pair == (HIGH, HIGH) for pair in rejected)
        fail(ValueError, read, rejected)
    print("All 256 double-high readings rejected. Blank, ambiguous, incomplete and unused ranks rejected.")
    for _ in range(32):
        p = w["Presenter"](bases, opening)
        c = w["Check"](record, p.first_message)
        assert c.finish(p.respond(c.challenge))
    p = w["Presenter"](bases, extract(changed))
    c = w["Check"](record, p.first_message)
    c.challenge = 1  # deterministic negative control
    assert not c.finish(p.respond(c.challenge))
    print("32 fresh Ristretto255 sessions accepted. Changed opening rejected at challenge 1.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    test()
