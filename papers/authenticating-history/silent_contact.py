"""Reproduce the silent write in silent-contact.md (Python 3.10+).

Exact rational enclosures use the local interval library. With --cell,
also exercise the repository's unmodified nominal simulator.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import exp, log
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
r = SimpleNamespace(**run_path(str(HERE / "read_bounds.py")))
Box, h, E = r.Box, r.h, r.exp
LOW, HIGH = Q(".997"), Q("1.003")


def age(u, mu):
    return (r.D+Q(".08")*(1-u)+Q(".1")*mu)/Q(".18")


def mark_start(scale):
    # First crossing of scale*h(t)=h(.02). Check strict inequalities on
    # either side and use only the enclosed interval in the remaining proof.
    left, right = Q(".019"), Q(".021")
    target = h(".02")
    for _ in range(32):
        mid = (left+right)/2
        y = scale*h(mid)
        if y.hi < target.lo:
            left = mid
        else:
            assert target.hi < y.lo
            right = mid
    assert (scale*h(left)).hi < target.lo < target.hi < (scale*h(right)).lo
    return Box(left, right)


def proof():
    assert E(r.a-Box(".5")).hi < (2*r.a).lo  # h increasing through age 1
    M = Box(".975")/h(".02")
    work = ((12*HIGH+3*HIGH*M+1)*r.a+Box("1.1")
            +Q("4.5")*HIGH*r.lm+Q("2.7")*HIGH*r.le)
    assert work.hi < 245 and r.G.hi < 4*LOW
    fast, slow = mark_start(HIGH), mark_start(LOW)
    assert Q(".019") < fast.lo < slow.hi < Q(".021")
    assert slow.hi+Q(".02")/LOW < Q(".042")
    assert fast.lo+Q("1.08")/HIGH > Q("1.095")
    assert slow.hi+Q("1.23")/LOW < Q("1.255")
    assert (Q("1.5")*h(1)).hi < Q(".9")
    f = r.root(lambda t: Q("1.8")*h(t)-Q(".9"), ".666573", ".666574")
    assert (1+r.D/Q(".08")).lo > Q("10.195") + Q(".042")
    mean = Box(".019", ".042")
    for lo, hi, a, b in [("10.045", "10.195", "1.014", "1.094"),
                          ("8.925", "9.075", "1.512", "1.60"),
                          ("9.485", "9.635", "1.263", "1.343")]:
        age(Box(lo, hi), mean).inside(a, b)
    # First two rows are the receivers of the late and early echoes,
    # respectively. The third is the simultaneous control.
    print("Echo age at reopening: early (1.014,1.094), late (1.512,1.60), tie (1.263,1.343).")
    eta = Q(".020")
    latest = 2*f.hi+Q("11.12")+2*eta+1
    earliest = 2*f.lo+Q("11.12")-2*eta+Q("1.095")
    assert latest < Q("13.494") < Q("13.50") < Q("13.508") < earliest
    assert 2*f.hi+Q("1.56") + Q(".025") + 1 + r.D.hi/Q(".08") < 16
    assert 2*f.hi+Q("11.12")+Q(".05")+Q("1.60") < 16
    print("At delay error 0.020, echoes end before 13.494 and the write starts after 13.508.")
    start = fast+Q("1.08")/HIGH
    fixed = (start-1)/4
    fixed.inside(".0241771813", ".0241771814")
    # Optimize the centre u of the early receiver's echo interval.
    mean_fast = fast+(1/r.lm-Q(".08"))/HIGH
    lower = 1+(r.D+Q(".1")*mean_fast-Q(".18")*start)/Q(".08")
    upper = 1+(r.D+Q(".1")*mean_fast-Q(".18"))/Q(".08")
    centre, width = (lower+upper)/2, (upper-lower)/6
    centre.inside("10.1317601298", "10.1317601300")
    width.inside(".0362657720", ".0362657721")
    lower.inside("10.0229628137", "10.0229628138")
    upper.inside("10.2405574460", "10.2405574461")
    # The control has the largest u of all intended unwritten receivers.
    vmax_u = Box("9.56")+3*width
    assert age(vmax_u, mean_fast).lo > Q("1.2541") > Q("1.2538") > slow.hi+Q("1.23")/LOW
    assert centre.lo-Q("9.56") > 4*width.hi
    assert (1+r.D/Q(".08")).lo > upper.hi+Q(".042")
    print("Common cut threshold in (0.0241771813,0.0241771814).")
    print("Optimized full-write tolerance in (0.0362657720,0.0362657721).")
    # Light and heavy triple, terminal C and cleanup.
    assert (r.G*h(".45")).hi < Q(".9") < (r.G*h(".46")).lo
    assert (Q("1.2")*h(1)).hi < Q(".670")
    heavy = r.G+Q(".6")
    assert Q(".0005")+(heavy*h(".31")).hi < Q(".9") < (heavy*h(".32")).lo
    assert 1+r.D.hi/Q(".18") < Q("6.10")
    assert Q(".08")*(9-f.lo-1)+Q(".30") < r.D.lo
    assert (Q(".9")*E("-7.5")).hi < Q(".0005")
    assert Q(".667")+Q("6.1") < 8
    # Optional clocked version, including crossing the physical contact.
    assert 2*f.hi+Q(".334")+Q(".1")+1 < Q("2.77")
    assert f.lo+170 > 163 and 16+Q(".46") < 20 and 20+Q("7.601") < 32
    print("Triple ages (0.31,0.32) vs (0.666,0.667). Terminal C age (0.45,0.46) vs silence.")


def deliver(cell, ports, t):
    for port in ports:
        cell.deliver(port, t)


def simulate(Cell, sign, errors, echoes=(True, True), wait=0):
    def fresh():
        return Cell([log(.3), log(1.2), log(.3)])

    def close(x, y):
        assert abs(x-y) < 2e-7, (x, y)

    def advance(t):
        for c in cells:
            c.run_to(t)
            assert c.minE > 50

    def read(t, ports, end):
        old = [len(c.fires) for c in cells]
        for c in cells:
            deliver(c, ports, t)
        advance(t+end)
        for c, n in zip(cells, old):
            assert len(c.fires)-n in (0, 1)
        return [c.fires[-1]-t if len(c.fires) > n else None for c, n in zip(cells, old)]

    triple = (0, 1, 2)
    source = fresh()
    deliver(source, triple, 0)
    source.run_to(1.1)
    assert len(source.fires) == 1
    f = source.fires[0]
    cells = [fresh(), fresh()]
    for i, c in enumerate(cells):
        delay = 1.28+(.28 if i else -.28)*sign
        deliver(c, triple, f+delay+errors[i])
    advance(4)
    for i, c in enumerate(cells):
        assert len(c.fires) == 1
        if echoes[i]:
            deliver(c, (1,), cells[1-i].fires[0]+9.56+errors[2+i])
    advance(13.5)
    for i, c in enumerate(cells):
        assert not any(t is not None for t in c.pulse)
        assert len(c.fires) == 1
        close(c.b, .18 if echoes[i] else .08)
        close(exp(c.z[1]), 1.2)
    advance(16)
    high = [bool(sign and (i == (sign < 0)) and echoes[i]) for i in range(2)]
    for i, c in enumerate(cells):
        assert c.P == 0 and not any(c.H)
        close(exp(c.z[1]), 1.2*exp(.6*high[i]))
        increments = [x for x in c.sections if x["kind"] == "ERROR" and x["dz"] > 1e-6]
        assert len(increments) == int(high[i])
        if increments:
            assert increments[0]["t0"] > 13.508
    T = 16+wait
    first = read(T, triple, 2)
    second = read(T+8, triple, 2)
    for i in range(2):
        assert (.31 < first[i] < .32) if high[i] else (.666 < first[i] < .667)
        if echoes[i]:
            close(first[i], second[i])
        else:
            assert second[i] is None
    if not all(echoes):
        return
    terminal = read(T+16, (1,), 2)
    for age_c, has_gain in zip(terminal, high):
        assert (.45 < age_c < .46) if has_gain else age_c is None
    final = read(T+32, triple, 8)
    for c, x in zip(cells, final):
        assert .31 < x < .32 and c.P == 0 and not any(c.H)
        assert all(t is None for t in c.pulse)
        for u, v in zip(c.y[:8], [.1, .025, .025, .025, log(.3), log(1.2)+.6, log(.3), .18]):
            close(u, v)


def examples(path):
    Cell = run_path(str(path))["Cell"]
    cases = 0
    for sign, errors in product((1, -1, 0), product((-.02, .02), repeat=4)):
        simulate(Cell, sign, errors)
        cases += 1
    for sign, delay in product((1, -1, 0), (0, 30, 300)):
        simulate(Cell, sign, (0,)*4, wait=delay)
        cases += 1
    print(f"Native simulator: {cases} complete runs including all 48 delay corners and waits 0,30,300.")
    for sign, pattern in product((1, -1, 0), ((False, True), (True, False), (False, False))):
        simulate(Cell, sign, (0,)*4, echoes=pattern)
    print("Nine omission controls: each missing echo is detected on the second triple.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = ArgumentParser()
    parser.add_argument("--cell", action="store_true", help="also run the NumPy/SciPy simulator")
    args = parser.parse_args()
    proof()
    if args.cell:
        examples(HERE.parents[1] / "learning-manufacture/dichotomy/read-at-entry/cell.py")
