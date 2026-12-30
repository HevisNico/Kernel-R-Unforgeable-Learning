"""Private first direction, public reference and timed readout on the same cells.

Python 3.10+ and libsodium. Public reproducible numerical fixture. No private
material here. The exact theorem requires a continuous, private initial reserve.
The two histories at equal energy in the proof need not both occur on a grid.
"""
from itertools import product
from math import exp, expm1, isfinite
from pathlib import Path
from random import Random
from runpy import run_path

HERE = Path(__file__).parent
b = run_path(str(HERE/"balance.py"))
w = run_path(str(HERE/"witness.py"))
echo = run_path(str(HERE/"echo.py"))
read_pair = echo["read_pair"]
a, h = b["a"], b["h"]
K = 0.3*expm1(0.6)*a*b["integral"](10-a, 1)
CORRECTION = (1+exp(0.0001))*K
CELLS, USED, BITS = 5120, 2560, 256
BOUND = (2**384 // w["Q"])*w["Q"]
LOW, HIGH = 0.3*exp(1.2), 0.3*exp(1.8)


def early(pair):
    """Only these two early charges enter the private sign reader."""
    if len(pair) != 2 or not all(isfinite(q) for q in pair):
        raise ValueError("invalid early reading")
    above = tuple(q > 0.0251 for q in pair)
    if above[0] == above[1]:
        raise ValueError("unresolved direction")
    return int(above[1])


def choose(e1, e2):
    """The selector sees two late reserve readings. No per-port calibration."""
    if not (50 <= e1 <= 100 and 50 <= e2 <= 100):
        raise ValueError("invalid late reading")
    estimate = exp(13)*(e2-e1)+CORRECTION
    return abs(estimate-25) <= 20


def samples(ports, x, age, errors):
    return tuple(0.025+errors[j]+(port.sensor*h(age) if j == x else 0)
                 for j, port in enumerate(ports))


def cost(ports, x, gap):
    return ports[x].work + exp(10*gap)*ports[1-x].work


def reference(ports, f, z, gap, start, age):
    """Simulator after closure. It has no access to the first direction."""
    work = f*exp(-10*start)+cost(ports, z, gap)+(1+exp(10*gap))*K
    return 100-exp(-10*age)*work


def synthetic_frame():
    rng = Random(85)
    ports = [b["port"](0.3, factors) for factors in product(b["BOX"], repeat=4)]
    signs = []
    forced = 0
    for i in range(CELLS):
        pair = ports[i % 16], ports[(i//16) % 16]
        x, u = rng.randrange(2), rng.uniform(0, 50)
        gap = rng.uniform(9e-6, 11e-6)
        sensed = early(samples(pair, x, rng.uniform(4e-6, 6e-6),
                               [rng.uniform(-8e-5, 8e-5) for _ in pair]))
        assert sensed == x
        f = u+cost(pair, x, gap)
        e1 = 100-exp(-10*rng.uniform(1.2999999, 1.3000001))*f+rng.uniform(-1e-6, 1e-6)
        # Reference chosen after closure, as a function of late public data.
        z = int(e1 >= 99.635) ^ (i % 2)
        e2 = reference(pair, f, z, rng.uniform(9e-6, 11e-6),
                       rng.uniform(2.9999999, 3.0000001),
                       rng.uniform(1.2999999, 1.3000001))+rng.uniform(-1e-6, 1e-6)
        keep = choose(e1, e2)
        if abs(u-25) <= 15.5:
            forced += 1
            assert keep
        if keep:
            # Independent diagnostic using per-port parameters. This is
            # never part of choose(), which only receives e1 and e2.
            assert all(0 < f-cost(pair, candidate, gap) < 50 for candidate in (0, 1))
            signs.append(sensed ^ z)
    assert len(signs) >= USED
    print(f"One episode: {len(signs):,}/{CELLS:,} kept, {forced:,} in guaranteed interior.")
    print("Both first directions feasible at every kept late state.")
    return tuple(signs[:USED])


def controls():
    outer = [b["port"](0.3, (v,)*4) for v in b["BOX"]]
    for x, age, e, f in product((0, 1), (4e-6, 6e-6), (-8e-5, 8e-5), (-8e-5, 8e-5)):
        assert early(samples(outer, x, age, (e, f))) == x
    # Match the entire first late state by translating the initial deficit.
    d = 1e-5
    delta = cost(outer, 1, d)-cost(outer, 0, d)
    assert 0 < delta < 1
    common = 25+cost(outer, 0, d)
    assert abs((25-delta)+cost(outer, 1, d)-common) < 1e-9
    for z in (0, 1):
        for f, ok in ((common, True), (cost(outer, 0, d), False),
                      (50+cost(outer, 1, d), False)):
            assert choose(100-exp(-13)*f, reference(outer, f, z, d, 3, 1.3)) == ok
    # Negative control: integer deficits have disjoint shifted supports.
    assert {cost(outer, 0, d)+j for j in range(51)}.isdisjoint(
           {cost(outer, 1, d)+j for j in range(51)})
    print(f"Same late state: AB deficit 25, BA deficit {25-delta:.8f} at birth.")
    print("Both exposed endpoints rejected. Integer-reserve control has disjoint supports.")


def opening(signs):
    if len(signs) != USED or any(type(x) is not int or x not in (0, 1) for x in signs):
        raise ValueError("insufficient or invalid signs")
    loops = [sum(signs[i:i+4]) % 2 for i in range(0, USED, 4)]
    rank = w["pack"](loops[BITS:])
    if rank >= BOUND:
        raise ValueError("unused rank")
    return rank % w["Q"], w["pack"](loops[:128]), w["pack"](loops[128:BITS])


def store(point):
    """Projection onto gains of the fixed first 256 cells, regardless of selection."""
    if point is not None and not w["valid"](point):
        raise ValueError("invalid point")
    # Two sensing episodes, writer at >=8 and optional burn four units later.
    # Peak bound is the previous residual plus each added response maximum.
    g1 = 0.3*exp(0.6)
    assert 0.1+0.6*h(1)*exp(-1.999/2)+2*g1*h(1) < 1
    assert 0.1+0.9*exp(-3.999/2)+LOW*h(1) < 1
    assert 0.1+0.9*exp(-3/2)+LOW*h(1) < 1
    assert HIGH < 4*0.997 and 0.9*exp(-13/2) < 0.005
    if point is None:
        return ((HIGH, HIGH),)*BITS
    word = int.from_bytes(point, "little")
    return tuple((LOW, HIGH) if (word >> j) & 1 else (HIGH, LOW) for j in range(BITS))


def probe(device, round_number):
    """Simulator side. Exercise both endpoints of the gap and timing errors."""
    packets = []
    for i, (ga, gb) in enumerate(device):
        k = i+round_number
        d1 = 0.395 if k & 1 else 0.405
        d2 = 0.395 if k & 2 else 0.405
        q = 0.105 if round_number == 0 else 0.1
        ab = echo["fire_age"](ga, gb, d1, q)
        ba = echo["fire_age"](gb, ga, d2, 0.1)
        packets.append((ab+(0.02 if k & 4 else -0.02),
                        ba+(0.02 if k & 8 else -0.02)))
    return tuple(packets)


def timed_point(packets):
    """Verifier side. No access to gains, initial charges or the witness."""
    if len(packets) != BITS:
        raise ValueError("missing cells")
    point = w["pack"](echo["decode"](ab, ba) for ab, ba in packets).to_bytes(32, "little")
    if not w["valid"](point):
        raise ValueError("noncanonical encoding")
    return point


def capture(bases, signs):
    try:
        witness = opening(signs)
    except ValueError:
        return None, store(None)
    return witness, store(w["phi"](bases, witness))


def check():
    controls()
    bases = w["draw_base"](), w["draw_base"]()
    signs = synthetic_frame()
    witness, device = capture(bases, signs)
    assert witness is not None
    point = timed_point(probe(device, 0))
    assert point == w["phi"](bases, witness)
    record = w["Record"]("reference-85", bases, (), b"", point)
    assert 0 < 2**384-BOUND < 2**253
    fail = w["expect_failure"]
    for bad in (signs[:-1], (1, 0, 0, 0)*(USED//4)):
        absent, invalid = capture(bases, bad)
        assert absent is None and all(pair == (HIGH, HIGH) for pair in invalid)
        fail(ValueError, timed_point, probe(invalid, 0))
    fail(ValueError, timed_point, probe(((LOW, LOW),)*BITS, 0))
    fail(ValueError, timed_point, probe(device[:-1], 0))
    for i in range(BITS):
        assert read_pair(device[i]) == ((point[i//8] >> (i % 8)) & 1)
        fail(ValueError, read_pair, (HIGH, HIGH))
    print("640 loops. All 256 public bits recovered from two FIRE ages per cell.")
    print("Blank, failed, short and unused-rank records rejected.")

    for j in range(1, 33):
        assert timed_point(probe(device, j)) == point
        p = w["Presenter"](bases, witness)
        c = w["Check"](record, p.first_message)
        assert c.finish(p.respond(c.challenge))
    changed = opening((1-signs[0],)+signs[1:])
    assert changed == (witness[0], witness[1] ^ 1, witness[2])
    assert w["phi"](bases, changed) != point
    p = w["Presenter"](bases, changed)
    c = w["Check"](record, p.first_message)
    c.challenge = 1  # deterministic negative control
    assert not c.finish(p.respond(c.challenge))
    print("32 repeated readbacks at gap and timestamp extremes with fresh sessions passed.")
    print("Changed angle rejected at challenge 1.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
