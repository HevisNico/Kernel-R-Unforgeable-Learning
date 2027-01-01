"""Checks for paired-read.md. Python 3.10+ standard library.

Analytic interval endpoints use the existing outward-rounded rational library.
The separate routing check enumerates incidences and controlled substitutions.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

s = SimpleNamespace(**run_path(str(Path(__file__).with_name("same_disk.py"))))
C, L, G, U, eps = s.C, s.L, s.G, s.U, s.EPS
Box, h, exp, a, D = s.Box, s.h, s.E, s.b.a, s.b.D
BIRTH = C + 2*L
FIRE = Q(".9")
DONE = Q("1.255")
MARK = Q(".042")
RATE = Q(".18")
DELAY = Q("5.57")
ERR = Q(".001")
SKEW = Q(".002") + 2*ERR


def preparation():
    s.cell_bounds()
    assert (2*L*h(1)).hi < FIRE
    assert (BIRTH*h(".666")).hi < FIRE < (BIRTH*h(".667")).lo
    f = Box(".666", ".667")
    y = 2*f + Q(".334")
    direct = f + Q("1.334") - 2
    back = y + Q(".334") - 2
    assert direct.lo == back.lo == 0
    assert direct.hi == Q(".001") and back.hi == Q(".002")
    assert (eps + (C+L)*h(1)).hi < Q(".837") < FIRE
    assert (eps + BIRTH*h(".60")).hi < FIRE
    assert (C*h(".72")+2*L*h(".70")).lo > FIRE
    assert back.hi + MARK < Q(".20")
    assert Q(".72") < Q("1.095") and back.hi+DONE < Q("1.83")
    assert (Box(".9")*exp(-(15-back.hi)/2)).hi < eps.lo
    assert (eps + (G+2*U)*h(".20")).hi < FIRE
    assert (G*h(".46")).lo > FIRE
    # Final view. In the equal-dose control only the B path is delayed.
    late = back + Q(".90")
    assert late.lo == Q(".90") and late.hi < Q(".92")
    assert (eps + (C+L)*h(1) + L*h(".12")).hi < Q(".882")
    assert (L*a).hi < Q(".45")
    echo = back + Q("2.30")
    assert Q(".92")+DONE < echo.lo
    # Any previously firing row can have at most two protected MARKs here.
    assert Q(".20") + 1 + (D/Box(".28")).lo > echo.hi + DONE
    # If the row was silent, a high centre now fires, after MARK.
    assert (Box(".9")*exp("-.19")+G*h(MARK)).hi < FIRE
    assert echo.hi + Q(".46") + Q("12.5") < 16
    assert Q(".08")+Q(".1") == RATE
    # Common six-slot finish.
    assert Q(".46") < Q(".50") and Q(".52")+MARK < Q(".90")
    assert (eps+C*h(".90")+2*L*h(".40")).hi < FIRE
    assert (C*h(".96")+2*L*h(".44")).lo > FIRE
    assert Q(".52")+DONE < Q("1.83")
    assert Q(".08")+6*Q(".2") >= Q("1.1")
    assert 2+(4+6)*16 == 162
    print("Both legs: outer ages (0, 0.001) and (0, 0.002).")
    print("Last B delayed by 0.90: excess < 0.882 through age 1.02, then no crossing.")
    print("After preparation: selected rate 0.18, other receiver rates 1.10.")


def routing():
    # One object, two readers. A view has one active (reader, sign) or none.
    # An intervention can supply the actual return to the object while
    # bypassing that reader. The object gets the same signal in either case.
    words = tuple(product(range(2), repeat=4))
    rails = [None] + list(product(range(2), repeat=2))
    empty = split = paired = replayed = delayed = 0

    def rows(local):
        # The first incomplete view raises the centre. It then stays high.
        return [w for w in words if all(local[j] == w[j] for j in range(4))]

    for contact in product(rails, repeat=4):
        offered = [None if r is None else r[1] for r in contact]
        obj = rows(offered)
        if None in contact:
            assert not obj
            empty += 1
        else:
            assert obj == [tuple(offered)]
            if len({r[0] for r in contact}) == 1:
                paired += 1
            else:
                split += 1
        for bypass in product(range(2), repeat=4):
            survivors = []
            for i in range(2):
                live = [r[1] if r and r[0] == i and not bypass[j] else None
                        for j, r in enumerate(contact)]
                survivors.extend((i, w) for w in rows(live))
                if not any(bypass) and rows(live):
                    # In this control all pulses still arrive. The last
                    # coincidence fails by the analytic late-B calculation.
                    assert not rows(live[:3] + [None])
                    delayed += 1
            expected = [(i, w) for i in range(2) for w in obj
                        if contact == tuple((i, bit) for bit in w)
                        and not any(bypass)]
            assert survivors == expected
            if obj and not survivors:
                replayed += 1
    assert (empty, split, paired, delayed) == (369, 224, 32, 32)
    assert replayed == 256*16 - paired
    print("625 contacts: 369 incomplete, 224 split, 32 original pairs.")
    print("10000 contact/bypass choices: 32 pairs, 4064 object only, 5904 neither.")
    print("32 matched-load controls: original object only in all 32.")


def clean():
    # Simultaneous triples on both sides. The return is timed by the peer.
    assert Q(".666")-ERR > Q(".001") and Q(".667")+ERR < 1
    assert Q(".001") >= ERR and 1+ERR < Q("1.01")
    assert 2*ERR <= Q(".002")
    assert DELAY > 1+DONE
    high = RATE + Q(".3")
    assert RATE*(DELAY-1) + high*Q(".15") < D.lo
    assert RATE*(DELAY-1) + high*(Q(".30")-MARK) > D.hi
    assert MARK < Q(".15")
    # At reopening the remaining wave already has age at least .15.
    assert (BIRTH*exp(-a*Q(".15"))*h(".85")).hi < Q(".792") < FIRE
    print("Clean opening: 0.15 to 0.30 after the return. Remaining excess < 0.792.")


def overlap():
    lo, hi = DELAY-SKEW, DELAY+SKEW
    assert SKEW == Q(".004")
    assert 1+2*ERR+hi+Q(".99") < Q("7.60")
    assert (BIRTH*exp(-a*MARK)*h(Q(".99")-MARK)).lo > Q(".9398") > FIRE
    duration = lo+MARK-1
    assert duration == Q("4.608")
    assert (D/duration).hi < Q(".199")
    # Even one recent arrival forces an extra .10 for >=1 unit of SLOW.
    assert RATE*duration + Q(".1") > D.hi
    assert DONE > 1 and DONE + 1 + DONE < lo
    assert DONE + 1 + MARK < Q("2.30")
    assert (D/(lo-Q("2.30"))).hi < Q(".281")
    assert Q(".281") + Q(".3") < Q("1.1")
    assert Q("1.23")/Q("1.003") > 1
    # Arbitrary residual charge of a READY sensor at the last possible expiry.
    rest = Box(".975")
    residual = rest*exp(-(lo-DONE-1)/2)
    assert residual.hi < Q(".187")
    m = rest/h(".02")
    assert (residual + Q("1.003")*m*h(".015")).hi < Q(".924")
    assert (Q(".997")*m*h(".021")).lo > rest.hi
    assert Q(".015") + Q(".02")/Q("1.003") > Q(".034")
    common = Q(".034")-Q(".021")-SKEW
    rate = Q("1.2")*Q(".997")*s.b.lm
    assert common == Q(".009") and (common*rate).lo > Q(".120")
    assert RATE+Q(".30") == Q(".48") > Q(".199")
    print("Any accepted pair: no new arrivals after F+1.255 and before its return.")
    print("All six MARKs overlap for >= 0.009. Each b rises by > 0.120 there.")
    print("Each b rises by exactly 0.30 across the return. No second pair.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    preparation()
    routing()
    clean()
    overlap()
