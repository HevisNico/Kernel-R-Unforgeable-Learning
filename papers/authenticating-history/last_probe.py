"""Last effective time for one common A+B pulse, using Appendix S's first pair.

This is an intervention experiment before the usual public release. The
readout is one named auxiliary at time 1.45. No later enrolment is run.
Python 3.10+, standard library. Run alongside merge_time.py and guard_bounds.py.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, isclose
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).parent
race = run_path(str(HERE/"merge_time.py"))
bounds = run_path(str(HERE/"guard_bounds.py"))
model, make_sensor = race["model"], race["sensor"]
a, h = model["a"], model["h"]
READ = 1.45


def enclosures():
    """Rational inequalities throughout the box. Corners are checked separately."""
    upper, response = bounds["upper"], bounds["response"]
    amin, amax = Q("1.38629"), Q("1.38630")
    lo, hi = Q(".997"), Q("1.003")
    log_lo, log_hi = bounds["log_bounds"](2)
    assert amin < 2*log_lo < 2*log_hi < amax
    m_min = lo*Q(".975")/response(".02")[1]
    m_max = hi*Q(".975")/response(".02")[0]
    assert m_max*response(".019")[1] < Q(".975") < m_min*response(".021")[0]
    assert 1+Q(".000011") < Q("1.23")  # both raw pulse slots free
    assert Q(".019")+Q("1.23")/hi > Q("1.245")
    assert Q(".021")+Q("1.23")/lo+Q(".000011") < Q("1.255")
    # The new pulse may begin while the old ERROR is still moving a gain.
    # Bound both gains above by their full-dose values throughout.
    assert 2*amin > upper(amax-Q(".5"))  # h increases up to age one
    q_max = Q(".1")+Q(".6")*(response(1)[1]+upper(".6")*response(".22")[1])
    assert q_max < Q(".706") and Q(".3")*upper(".6") < 4*lo
    # The new raw pulse is at most .22 old through the readout.
    slope = m_min*amin/upper(amax*Q(".22"))-Q(".4875")
    assert slope > 36 and slope*Q(".03") > Q(".975")
    assert Q("1.36")+Q(".03")+Q(".02")/lo < Q("1.45")
    assert Q("1.23")+Q("1.08")/hi > Q("1.45")  # still SILENT
    ls_min, ls_max = Q("1.96173"), Q("1.96174")
    assert ls_min < 3*log_lo/Q("1.06") < 3*log_hi/Q("1.06") < ls_max
    derivative = Q(".8")*lo*ls_min/upper(hi*ls_max*Q(".22"))
    assert derivative > Q("1.0149")
    assert 2*Q(".000004") < derivative*Q(".000009")
    print("Box bounds: q < 0.706, READY slope > 36, readout derivative > 1.0149.")


def read(port, theta, s):
    """Charge at READ for first return theta and second pulse arrival s."""
    assert 1.23 <= s <= 1.36 and 1.245 < theta < 1.255
    # An ERROR sensor ignores raw drive until theta. If s equals theta,
    # its charge is already at rest and the full new pulse is available.
    start = max(theta, s)
    # The waveform has decayed since s, even while the gate was closed.
    amplitude = port.gain*exp(-a*(start-s))
    lo, hi = 0.0, 0.03
    assert amplitude*h(hi) > 0.975
    for _ in range(52):
        age = (lo+hi)/2
        if amplitude*h(age) < 0.975:
            lo = age
        else:
            hi = age
    mark = start+hi
    silent = mark+(port.silent-port.mark)
    assert silent < READ < silent+(port.error-port.silent)
    m = 0.8*exp(-port.rates[1]*(READ-silent))
    drive = port.gain*a*exp(-a*(mark-s))
    # Derivative of the second MARK date with respect to effective start.
    dt = amplitude*a*exp(-hi/2)/(drive-0.4875)
    assert dt > 1 and m*port.rates[1]*dt > 1.0149
    return m


def compare(port, d, s):
    duration = port.ready
    c = duration+d
    first = read(port, duration, s)
    second = read(port, c, s)
    effective_gap = max(c, s)-max(duration, s)
    assert isclose(effective_gap, min(d, max(c-s, 0)), abs_tol=1e-15)
    if s < c:
        assert second-first > 1.0149*effective_gap
        if s <= duration:
            assert second-first > 2*4e-6
    else:
        assert first == second
    return first, second


def check():
    enclosures()
    ports = [make_sensor(f) for f in product(model["BOX"], repeat=4)]
    cases = 0
    for pa, pb, d in product(ports, ports, (9e-6, 11e-6)):
        port = max((pa, pb), key=lambda p: p.ready)
        duration, c = port.ready, port.ready+d
        for s in (1.23, duration, duration+d/2, c-1e-7, c, c+1e-7, 1.36):
            compare(port, d, s)
            cases += 1
    print(f"{cases:,} corner probes including arrivals at both first return dates.")
    port = make_sensor(model["NOMINAL"])
    d = 1e-5
    c = port.ready+d
    print("Nominal probe start     A first       A second      charge gap at 1.45")
    for s in (1.23, port.ready, c-5e-6, c-1e-6, c, c+1e-6, 1.36):
        first, second = compare(port, d, s)
        print(f"{s:20.6f}    {first:.9f}   {second:.9f}   {second-first:.8e}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
