"""Rational bounds and discrete wiring checks for order-gate.md.

Python 3.10+ standard library. The six-cell timing boxes are premises from
PR 167. This file checks their use, including the final training emission.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

s = SimpleNamespace(**run_path(str(Path(__file__).with_name("same_disk.py"))))
C, L, G, U, h, exp, eps = s.C, s.L, s.G, s.U, s.h, s.E, s.EPS
LIMIT = Q(".9")
DELAY = Q(".81")
WORDS = ("AABEACCDB", "AACEABBDC")
MASKS = dict(A="ac", B="ad", C="bc", D="bd", E="abcd")
RIGHT = ("acd", "abc")


def dates():
    s.cell_bounds()
    assert (2*L*h(1)).hi < LIMIT
    assert ((C+2*L)*h(".666")).hi < LIMIT < ((C+2*L)*h(".667")).lo
    start = s.Box(".666", ".667") + Q(".334")
    assert start.lo == 1 and start.hi == Q("1.001")
    # Ranges for single-input upstream spikes and old-letter lag, PR 167 p. 6.
    ninth = start - 1 + 1 + s.Box(".648", ".659") + s.Box(".306", ".310")
    seen = ninth + DELAY - Q("2.76")
    assert (seen.lo, seen.hi) == (Q(".004"), Q(".020"))
    fast = s.Box("1.724", "1.737") + DELAY - 2
    slow = s.Box("1.844", "1.858") + DELAY - 2
    assert (fast.lo, fast.hi) == (Q(".534"), Q(".547"))
    assert (slow.lo, slow.hi) == (Q(".654"), Q(".668"))
    # Coefficients of 32*m cancel at both transitions in the schedule.
    assert 258 - (1-32+256+Q(".001")) > 32
    assert 258 + 2 - (1-32+256+Q("2.76")) > 32
    assert 32 - 2 == 30
    print("Fixed wire: lesson nine (0.004, 0.020), match (0.534, 0.547), "
          "mismatch (0.654, 0.668).")


def receiver():
    # Low, early pair. Covers the lesson-nine pair and the matching command.
    assert (eps + (C+2*L)*h(".60")).hi < LIMIT
    assert Q(".55") + Q(".042") < Q(".60")
    assert (C*h(1)+2*L*h(".45")).lo > Q(".91567") > LIMIT
    assert (eps+C*h(1)).hi < LIMIT
    # Late pair, before expiry of C and over every interval after expiry.
    assert (eps+C*h(1)+2*L*h(".35")).hi < LIMIT
    envelope = []
    for i in range(67):
        age = min(1, Q(36+i, 100))
        envelope.append((eps + C*h(1)*exp(-Q(i, 200)) + 2*L*h(age)).hi)
    assert max(envelope) < Q(".88673") < LIMIT
    assert 1 + Q(67, 100) >= 1 + Q(".668")
    assert (s.Box(".9")*exp(-(30-Q("1.67"))/2)).hi < eps.lo
    # High, including the two raised outer gains, through the common suffix.
    assert (eps + (G+2*U)*h(".20")).hi < Q(".755") < LIMIT
    assert (G*h(".46")).lo > LIMIT
    assert Q(".67") + Q("1.255") < Q(".20") + Q("1.83")
    assert 1 < Q("1.095") and 1 + Q("12.5") < 16
    assert Q(".02")+Q(".042") < Q(".20") < Q(".46") < Q(".50")
    assert Q(".67")+Q(".042") < Q(".20")+Q("1.83")
    assert (eps+C*h(".90")+2*L*h(".40")).hi < LIMIT
    assert (C*h(".96")+2*L*h(".44")).lo > LIMIT
    assert Q(".08") + 6*Q(".2") >= Q("1.1")
    print("Match: excess at age one > 0.91567 if still READY.")
    print("Mismatch: 67 intervals after C expires, excess < 0.88673.")
    print("Raised centre: FIRE in (0.20, 0.46), all ERRORs protected.")


def train(word):
    # Discrete crossing classes from PR 167: an active strong port fires.
    gains = [[0, 0] for _ in range(3)]

    def pulse(cell, ports):
        if any(gains[cell][p] == 3 for p in ports):
            return True
        assert sum(gains[cell][p] for p in ports) <= 3
        for p in ports:
            gains[cell][p] += 1
        return False

    emissions = []
    for k, letter in enumerate(word, start=1):
        active = []
        for i, pair in enumerate(("ab", "cd")):
            if pulse(i, [j for j, p in enumerate(pair) if p in MASKS[letter]]):
                active.append(i)
        if pulse(2, active):
            emissions.append(k)
    assert emissions == [9] and gains[:2] == [[3, 3], [3, 3]]
    return gains[2]


def wiring():
    # Derive the early input from the double-pulsed upstream cell on the right.
    trained = [train(word) for word in WORDS]
    assert trained == [[2, 3], [3, 2]]
    early = [next(i for i, pair in enumerate(("ab", "cd"))
                  if all(p in mask for p in pair)) for mask in RIGHT]
    assert early == [1, 0]
    rails = [None] + list(product(range(2), repeat=2))
    hits = 0
    cases = 0
    for incoming in product(rails, repeat=4):
        for query in product(range(2), repeat=4):
            survivors = []
            for bank in range(2):
                # Nine-lesson observations come first. Missing blocks stay silent.
                local = [r[1] if r is not None and r[0] == bank else None
                         for r in incoming]
                high = any(bit is None for bit in local)
                for bit, cmd in zip(local, query):
                    if bit is None or trained[bit][early[cmd]] == 2:
                        high = True
                if not high:
                    survivors.append(bank)
            expected = [bank for bank in range(2)
                        if incoming == tuple((bank, bit) for bit in query)]
            assert survivors == expected
            hits += len(survivors)
            cases += 1
    assert cases == 10000 and hits == 32
    print("Two banks, four views: 10000 contact/query pairs. "
          "32 unique matches, 9968 with no survivor.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    dates()
    receiver()
    wiring()
