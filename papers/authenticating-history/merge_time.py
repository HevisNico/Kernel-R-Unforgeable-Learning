"""When two selected first histories coalesce. Python 3.10+, no packages.

These are checks of the physical suffix, with no transition log. A sensor
mode at a transition is the mode following that transition. See Appendix W.
"""
from dataclasses import dataclass
from itertools import product
from math import exp, expm1, log1p
from pathlib import Path
from runpy import run_path

model = run_path(str(Path(__file__).with_name("balance.py")))
h, error_rate = model["h"], model["le"]
REST = 0.025


@dataclass(frozen=True)
class Sensor:
    gain: float
    mark: float
    silent: float
    error: float
    ready: float
    rates: tuple

    def state(self, age):
        if age <= 0 or age >= self.ready:
            return "READY", REST
        if age < self.mark:
            return "READY", REST+self.gain*h(age)
        if age < self.silent:
            return "MARK", exp(-self.rates[0]*(age-self.mark))
        if age < self.error:
            return "SILENT", 0.8*exp(-self.rates[1]*(age-self.silent))
        return "ERROR", 0.1*exp(-self.rates[2]*(age-self.error))


def sensor(factors):
    gain = model["M"]*factors[0]
    lo, hi = 0.019, 0.021
    assert gain*h(lo) < 0.975 < gain*h(hi)
    for _ in range(55):
        u = (lo+hi)/2
        if gain*h(u) < 0.975:
            lo = u
        else:
            hi = u
    mark = (lo+hi)/2
    silent = mark+0.02/factors[1]
    error = silent+1.06/factors[2]
    ready = error+0.15/factors[3]
    rates = tuple(model[name]*f for name, f in zip(("lm", "ls", "le"), factors[1:]))
    assert 1.095 < error < 1.11 < ready < 1.255
    return Sensor(gain, mark, silent, error, ready, rates)


def compare(port, gap):
    c = port.ready+gap
    # Probe both sides of each change. An exact endpoint is treated by
    # the analytic right-continuous rule, not floating-point subtraction.
    knots = (0, port.mark, port.silent, port.error, port.ready)
    times = sorted([time+delay for time in knots for delay in (0, gap)])
    for lo, hi in zip(times, times[1:]):
        for t in (lo+1e-9, (lo+hi)/2, hi-1e-9):
            assert 0 < t < c
            assert port.state(t) != port.state(t-gap)
    for t in (1.2, port.ready, c-1e-7):
        early, late = port.state(t), port.state(t-gap)
        expected = REST*exp(port.rates[2]*max(0, port.ready-t))*expm1(
            port.rates[2]*min(gap, c-t))
        assert abs(late[1]-early[1]-expected) < 1e-15
    assert port.state(c+1e-9) == port.state(c+1e-9-gap) == ("READY", REST)
    assert c < 1.28


def staircase():
    """Mask squares close first. Check all permitted sets of prior disclosures per square."""
    # Nanoticks beyond 1.25, so equality and ties have an exact convention.
    groups = [(9000,)*4]*384 + [(10000,)*4]*128 + [(11000,)*4]*128
    report = []
    for t in (8999, 9000, 9999, 10000, 10999, 11000):
        hidden = []
        for times in groups:
            possible = {min(times[j] for j in range(4) if not ((prior >> j) & 1)) <= t
                        for prior in range(15)}
            assert len(possible) == 1
            hidden.append(possible.pop())
        if any(hidden[384:]):
            assert all(hidden[:384])
        report.append(sum(hidden[384:]))
    assert report == [0, 0, 0, 128, 128, 256]
    # The first erased edge, not the last one, hides a parity.
    times = (9000, 9500, 10000, 11000)
    assert min(times) == 9000 and min(times[1:]) == 9500
    print("Key entropy at cuts 1.250008999, 1.250009, 1.250009999, 1.250010, "
          "1.250010999, 1.250011:", *report)


def check():
    ports = [sensor(f) for f in product(model["BOX"], repeat=4)]
    for left, right, gap in product(ports, ports, (9e-6, 11e-6)):
        compare(max((left, right), key=lambda s: s.ready), gap)
    print("512 endpoint combinations: the slower named sensor distinguishes both orders before the cut.")
    nominal = sensor(model["NOMINAL"])
    assert abs(nominal.ready-1.25) < 1e-14
    gap = 1e-5
    compare(nominal, gap)
    print(f"Nominal merge {nominal.ready+gap:.6f}. Modes at 1.250005:",
          nominal.state(1.250005)[0], nominal.state(1.250005-gap)[0])
    eps = 1e-6
    width = log1p(2*eps/REST)/error_rate
    assert 0 < width < gap
    print(f"Charge-only blind width at absolute error 1e-6: {width:.10e}.")
    staircase()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
