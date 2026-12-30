"""Four fixed readings of cumulative work during the first pair of Appendix S.

Python 3.10+, standard library. The rational bounds apply throughout the
fabrication box. The numerical examples check the formula independently.
The topological lower bound on the number of summaries is a separate proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, expm1, fsum
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).parent
bounds = run_path(str(HERE/"guard_bounds.py"))
upper, response = bounds["upper"], bounds["response"]
log_bounds, ceiling = bounds["log_bounds"], bounds["ceiling"]
model = run_path(str(HERE/"balance.py"))
a, M, h = model["a"], model["M"], model["h"]
TIMES = tuple(map(Q, (".01", ".03", ".05", "1.11")))
DURATIONS = tuple(map(Q, (".02", "1.06", ".15")))
WEIGHTS = tuple(map(Q, ("1", ".8", ".9")))  # ERROR includes eight gains per drain


def certify():
    """For C = max absolute work difference / gap, bound each factor gap by c*C."""
    fmin, fmax = Q(".997"), Q("1.003")
    gap_max = Q(".000011")
    a_lo, a_hi = Q("1.38629"), Q("1.38630")
    log2lo, log2hi = log_bounds(2)
    assert a_lo < 2*log2lo < 2*log2hi < a_hi
    m_lo, m_hi = (Q(".975")/v for v in reversed(response(".02")))
    lo, hi = Q(".019"), Q(".021")
    assert 0 < TIMES[0]-gap_max < TIMES[0] < lo
    assert fmax*m_hi*response(lo)[1] < Q(".975") < fmin*m_lo*response(hi)[0]
    # h'(t) = a exp(-a t) - h(t)/2. First establish monotonicity on [0,hi].
    assert upper((a_hi-Q(".5"))*hi) < 2*a_lo
    hp_min = a_lo/upper(a_hi*hi)-response(hi)[1]/2
    assert hp_min > 0 and response(hi)[1]/(fmin*hp_min) < Q(".022")
    assert m_lo*a_lo/upper(a_hi*TIMES[0]) > 47
    coefficients = [Q(1, 47)]
    onset = Q(".022")*coefficients[0]  # tau difference divided by C
    # In a common drain the current is w L exp(-L(t-s)). Bound its
    # derivative in the relative rate from below and in the onset from above.
    logs = (log_bounds("1.25"), (3*log2lo, 3*log2hi), (2*log2lo, 2*log2hi))
    x_bounds = tuple(map(Q, (".124", ".024", ".140")))
    rate_min = tuple(map(Q, ("8", "1.48", "6")))
    onset_max = tuple(map(Q, ("126", "3.2", "78")))
    duration_lipschitz = (Q(".021"), Q("1.067"))
    for j, t in enumerate(TIMES[1:]):
        duration, weight = DURATIONS[j], WEIGHTS[j]
        lam_lo, lam_hi = (v/duration for v in logs[j])
        next_lo, next_hi = lo+duration/fmax, hi+duration/fmin
        assert hi < t-gap_max < t < next_lo
        x = x_bounds[j]
        assert fmax*lam_hi*(t-lo) < x < 1
        assert weight*lam_lo*(1-x)/upper(x) > rate_min[j]
        assert weight*(fmax*lam_hi)**2 < onset_max[j]
        coefficients.append((1+onset_max[j]*onset)/rate_min[j])
        if j < 2:
            assert duration/fmin**2 < duration_lipschitz[j]
            onset += duration_lipschitz[j]*coefficients[-1]
        lo, hi = next_lo, next_hi
    assert max(coefficients) < Q("9.679") < 10
    print("Upper factor-gap coefficients:", *(ceiling(v) for v in coefficients))
    print("Maximum separation >= gap times largest relative mismatch / 10.")


def pulse(factors):
    """Terms of one isolated pulse as (start, duration, initial work, rate)."""
    sensor = M*factors[0]
    lo, hi = .019, .021
    assert sensor*h(lo) < .975 < sensor*h(hi)
    for _ in range(50):
        t = (lo+hi)/2
        if sensor*h(t) < .975:
            lo = t
        else:
            hi = t
    start = (lo+hi)/2
    terms = [(0., 1., .3*a, a), (0., start, sensor*a, a)]
    for j, base in enumerate((model["lm"], model["ls"], model["le"])):
        rate = base*factors[j+1]
        length = float(DURATIONS[j])/factors[j+1]
        terms.append((start, length, float(WEIGHTS[j])*rate, rate))
        start += length
    return terms


def work(terms, start, end):
    """Integrate the piecewise exponential terms over [start,end]."""
    costs = []
    for t, duration, amplitude, rate in terms:
        lo, hi = max(start, t), min(end, t+duration)
        if hi > lo:
            costs.append(amplitude/rate*exp(-rate*(lo-t))*(-expm1(-rate*(hi-lo))))
    return fsum(costs)


def contrasts(left, right, gap):
    pa, pb = pulse(left), pulse(right)
    delta = []
    for t in map(float, TIMES):
        ab = work(pa, 0, t)+work(pb, 0, t-gap)
        ba = work(pb, 0, t)+work(pa, 0, t-gap)
        direct = work(pa, t-gap, t)-work(pb, t-gap, t)
        assert abs(ab-ba-direct) < 4e-15
        delta.append(direct)
    # Once both pulses finish, the two unweighted work totals agree.
    assert work(pa, 0, 1.28) == work(pa, 0, 1.28-gap)
    assert work(pb, 0, 1.28) == work(pb, 0, 1.28-gap)
    return delta


def check():
    certify()
    corners = list(product(model["BOX"], repeat=4))
    checked = 0
    for left, right, gap in product(corners, corners, (9e-6, 1e-5, 11e-6)):
        delta = contrasts(left, right, gap)
        mismatch = [x-y for x, y in zip(left, right)]
        if left == right:
            assert not any(delta)
        else:
            first = next(i for i, v in enumerate(mismatch) if v)
            assert not any(delta[:first]) and delta[first]*mismatch[first] > 0
            assert max(map(abs, delta)) >= gap*max(map(abs, mismatch))/10
        checked += 1
    print(f"{checked} ordered corner/gap tests. Matched controls coincide.")
    for name, right in (("All four changed", corners[-1]), ("Only ERROR changed", corners[1])):
        delta = contrasts(corners[0], right, 1e-5)
        print(f"{name}, AB minus BA:", *(f"{v:.8e}" for v in delta))
    print("Gap 1e-5 and mismatch 0.006: absolute reading errors below 3e-9 suffice.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
