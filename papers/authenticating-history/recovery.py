"""Reproduce the inequalities and finite routing checks of recovery.md.

Python 3.10+ standard library. No data, private inputs or hardware required.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

s = SimpleNamespace(**run_path(str(Path(__file__).with_name("same_disk.py"))))
Box, h, exp, D, a = s.Box, s.h, s.E, s.b.D, s.b.a
L, C, G, EPS = s.L, s.C, s.G, s.EPS
LOW = 2*L + C
FULL = Q("1.1")
START = Q(".08")
FIRE = Q(".9")
JITTER = Q(".02")
MARK = Q(".042")
ERR = Q("1.095")
DONE = Q("1.255")
SLOT = 16


def preparation():
    s.cell_bounds()
    # Native sign sources with simultaneous contact, before row time 1.
    assert (2*L*h(1)).hi < FIRE
    assert (LOW*h(".666")).hi < FIRE < (LOW*h(".667")).lo
    assert Q(".666") + Q(".334") == 1
    assert Q(".667") + Q(".353") == 1 + JITTER
    assert 1 + (4+6)*SLOT == 161
    print("Source FIRE in (0.666, 0.667). Fixed delays meet every row window.")
    assert G.lo > C.hi
    assert (EPS + C*h(1)).hi < FIRE
    assert (Box(".9")*exp(-Q(SLOT-1, 2))).hi < EPS.lo
    assert (EPS + LOW*h(".60")).hi < FIRE
    assert (C*h(".72") + 2*L*h(".70")).lo > FIRE
    assert (EPS + (G+2*L)*h(".062")).hi < FIRE
    assert (G*h(".46")).lo > FIRE
    assert JITTER + MARK == Q(".062")
    assert Q(".46") < Q(".50")
    assert Q(".52")+MARK < Q(".90")
    assert (EPS + C*h(".90") + 2*L*h(".40")).hi < FIRE
    assert (C*h(".96") + 2*L*h(".44")).lo > FIRE
    assert Q(".96") < ERR
    assert Q(".52") + DONE < Q("1.83")
    assert Q(".96") + Q("12.5") < SLOT
    assert START + 5*Q(".2") < FULL <= START + 6*Q(".2")
    print("Four view slots: matched low FIRE in (0.60, 0.72), first miss silent.")
    print("Six common slots: high FIRE before 0.46, low FIRE in (0.90, 0.96).")


def routing():
    # A bit names the sole active rail. None means neither rail is active.
    # Enumerate two banks, including split incidence and missing angles.
    words = list(product(range(2), repeat=4))
    rows = list(product(range(2), words))
    rail_choices = [None] + list(product(range(2), repeat=2))
    clean = empty = 0
    for incoming in product(rail_choices, repeat=4):
        surviving = []
        for bank, word in rows:
            high = False
            b = START
            for j, rail in enumerate(incoming):
                # The actual rail feeds both outer ports of its wired rows.
                if not high and rail != (bank, word[j]):
                    high = True
            for _ in range(6):
                if high:
                    b = min(FULL, b + Q(1, 5))
            assert b in (START, FULL)
            if b == START:
                surviving.append((bank, word))
        same_bank = (None not in incoming and
                     len({bank for bank, bit in incoming}) == 1)
        if same_bank:
            assert surviving == [(incoming[0][0], tuple(bit for bank, bit in incoming))]
            clean += 1
        else:
            assert not surviving
            empty += 1
    assert (clean, empty) == (32, 593)
    print(f"Two banks: {clean} complete routings select the unique expected row.")
    print(f"All {empty} missing or split routings leave every row at the cap.")


def clean_read():
    # Complete triples at 0, 11.70, 16, 20. Outer delays in [0,.02].
    t = Q("11.70")
    end_mark = JITTER + MARK
    assert Q(".72") + 1 < t
    assert START + 3*Q(".1") == Q(".38") < FULL
    # By t+.25 the largest possible accumulated SLOW integral is too small.
    # By t+.40 even the smallest possible integral suffices.
    at_25 = START*(t-Q(".60")-1) + Q(".38")*Q(".25")
    at_40 = START*(t-Q(".72")-1) + Q(".38")*(Q(".40")-end_mark)
    assert end_mark < Q(".25") and at_25 < D.lo <= D.hi < at_40
    age = Q(".25")-JITTER
    tail = LOW*(exp(-a*age) - Box(".25"))
    assert tail.hi < Q(".86") < FIRE
    assert Q(".40") < 1 and 1 + JITTER < ERR
    assert t + JITTER + DONE < 16
    # After the triple every gain took exactly one dose. No cap binds.
    assert (LOW*exp(".6")).hi < 4*Q(".997")
    residue = Box(".9") * exp(-(16-t-1-JITTER)/2)
    assert (residue + LOW*exp(".6")*h(".062")).hi < FIRE
    assert (G*h(".46")).lo > FIRE
    assert Q(".46") + 1 + (D/Box(".38")).hi < 4
    assert JITTER + DONE < Q("1.83")
    print("Clean read: 0.25 < reopening minus 11.70 < 0.40, tail excess < 0.86.")
    print("Last two FIRE ages both in (0.062, 0.46). Clean b: 0.08 -> 0.38.")


def certificate():
    # The compulsory triple and direct observation suffice for soundness.
    err = Q(".01")
    z = Q("11.70")
    end_mark = JITTER + MARK
    assert Q(".60")-err > 0 and Q(".72")+err < 1
    assert 2*err < Q("1.83") and 162-err > 161
    assert z + Q(".99") + err < Q("12.71")
    assert Q("12.71") + err == Q("12.72")
    # Upon reopening by z+.062 all three tails force another FIRE.
    width = Q(".99") - end_mark
    assert width == Q(".928")
    assert (LOW*exp(-a*end_mark)*h(width)).lo > Q(".91077") > FIRE
    old_length = z + end_mark - (1+err) - 1
    assert old_length == Q("9.752")
    assert (D/old_length).hi < Q(".094")
    # Even a busy sensor has a whole MARK since the observed FIRE.
    assert z - DONE > 1+err
    assert Q(".02")/Q(".997") < MARK
    dose = 3*Q(".1")
    assert Q(".094") + dose < FULL
    assert START + dose == Q(".38") > Q(".094")
    print("One FIRE and silence: a reopened row would reach excess > 0.91077.")
    print("b(first) < 0.094. Three protected MARKs force a rise of at least 0.30.")

    later_recovery = 1 + (D/Box(".38")).hi
    assert later_recovery < Q("3.412")
    assert old_length + 1 - later_recovery > Q("7.34")
    print("Every later recovery is shorter by more than 7.34 model time units.")

    # Separate output check independent of the later sensor phases.
    assert Q(".062")-err > 0 and Q(".46")+err < Q(".50")
    new_length = Q("20.5")+err-(16-err)-1
    assert new_length == Q("3.52")
    assert (D/new_length).lo > Q(".26") > Q(".094")
    assert Q("4.52") < 16-err-(1+err) == Q("14.98")
    print("Three-FIRE check: b(third) > 0.26. Short gap < 4.52, long gap > 14.98.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    preparation()
    routing()
    clean_read()
    certificate()
