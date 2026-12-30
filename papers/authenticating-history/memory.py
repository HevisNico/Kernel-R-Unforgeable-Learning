"""Common birth and two returning excursions. Python 3.10+ standard library.

Rational inequalities certify strict margins. Floating point checks illustrate
the identities proved in memory.tex. Dependencies are in this directory.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, expm1, fsum, isclose, log, log1p
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).parent
race = run_path(str(HERE/"merge_time.py"))
model, sensor = race["model"], race["sensor"]
bounds = run_path(str(HERE/"guard_bounds.py"))
lower, upper = bounds["lower"], bounds["upper"]
logs, response = bounds["log_bounds"], bounds["response"]
cell = model["cell"]
a, Term, h = model["a"], cell["Term"], model["h"]
g = 1.2*exp(.6)
ell = cell["crossing"](0., g)
R = 1+log(2.5)/1.1


def certify():
    q = Q
    lo, hi = q(".997"), q("1.003")
    a0, a1 = q("1.38629"), q("1.38630")
    l0, l1 = logs(2)
    assert a0 < 2*l0 < 2*l1 < a1 and 2*a0 > upper(a1-q(".5"))
    m0, m1 = (q(".975")/x for x in reversed(response(".02")))
    assert hi*m1*response(".019")[1] < q(".975") < lo*m0*response(".021")[0]
    assert q(".021")+q(".02")/lo < q(".042")
    assert q(".019")+q("1.08")/hi > q("1.095")
    assert q(".021")+q("1.23")/lo < q("1.255")
    mark = logs("1.25")[1]/q(".02")
    err = a1/q(".15")
    assert (12*hi+3*hi*m1+1)*a1+q("1.1")+q("4.5")*hi*mark+q("2.4")*hi*err < 242
    # Second pair reverses the order. log(1+x) lies between x/(1+x) and x.
    x0, x1 = (lower(1)-1)/upper(14), (upper(1)-1)/lower(14)
    assert q("1.428e-7") < x0/(1+x0)/10 < x1/10 < q("1.429e-7")
    h0, h1 = response(1)
    assert q(".1")+q(".6")*h1*(1/lower(".15")+upper(".6")) < q(".998")
    assert q(".1")+q(".6")*lower("1.2")*h0 > q("1.2")
    # At t=6 the latest possible end of an outer input was before 2.41.
    assert q(".1")+q(".9")/lower("1.795")+q("1.2")*h1 < q(".93")
    gain = q("1.2")*upper(".6")
    assert gain < 4*lo and q(".3")*upper("1.2") < 4*lo
    assert q(".9")/lower("1.5")+gain*response(".25")[1] < q(".9")
    assert gain*response(".44")[1] < q(".9") < q("1.2")*lower(".6")*response(".46")[0]
    log25 = (l0+logs("1.25")[0], l1+logs("1.25")[1])
    assert 1+log25[1]/q(".08") < q("12.454")
    assert q("1.832") < 1+log25[0]/q("1.1") < 1+log25[1]/q("1.1") < q("1.834")
    assert q(".11")*(1-1/lower("8.32")) > q(".1099")
    assert q(".1099")/q(".08") > upper(".31") and q("24.2")/q(".04") < lower("6.41")
    assert q(".41")+q("1.255") < q("1.832")
    delta = q(".075")*(lower("3.9")-upper("1.1"))/upper("7.39")
    assert delta > q(".0021") and delta/242 > q("8e-6")
    rho = 1/lower("13.8")
    assert rho < q("1.1e-6") and 1+6*q(".000008") > 1/(1-rho)
    print("Rational guards verified over the fabrication and fixed timing boxes.")


def echo():
    tiny = log1p(expm1(1)*exp(-14))/10
    print(f"Opposite second pair, gap {tiny:.11e}.")
    cases = list(product(model["BOX"], repeat=4))
    # Common main work cancels within each pair. The sensor cost is
    # independent of the current outer gains, including both ERROR doses.
    costs = [model["port"](.3, f).work for f in cases]
    for x, y in product(costs, repeat=2):
        residual = (x-y)*(exp(14)*expm1(10*tiny)-expm1(1))
        assert abs(residual) < 1e-9
    print(f"First-order cancellation checked on {len(costs)**2} ordered corners.")
    assert cell["crossing"](0, .6) is None
    print(f"Control A+B silent. Learned A+B fires at age {cell['crossing'](0, .6*exp(1.2)):.8f}.")


def auxiliary(t, port):
    # No actuation in the returning excursions. b is already capped.
    yield Term(t, t+port.mark, port.gain*a, a)
    for start, stop, level, rate in zip((port.mark, port.silent, port.error),
                                       (port.silent, port.error, port.ready),
                                       (1., .8, .1), port.rates, strict=True):
        yield Term(t+start, t+stop, level*rate, rate)


def excursion(pa, pb, pc, delay, theta):
    end = ell+R
    terms = [Term(0, ell, g*a, a), Term(ell, ell+1, a, a),
             Term(ell+1, end, 1.1, 0), *auxiliary(0, pc),
             *auxiliary(ell+delay, pa), *auxiliary(ell+.25, pb)]
    assert all(t.stop <= end for t in terms)
    d = fsum([theta*exp(-10*end), *(t.deficit(end) for t in terms)])
    wait = log(d/theta)/10
    assert .1099 < d < 24.2 and .031 < wait < .641
    assert abs(d*exp(-10*wait)-theta) < 1e-15
    work = fsum(t.amplitude*model["integral"](-t.rate, t.stop-t.start) for t in terms)
    return end+wait, work


def check():
    certify()
    echo()
    print(f"C FIRE age {ell:.10f}. Protected duration {R:.10f}.")
    ports = [sensor(f) for f in product(model["BOX"], repeat=4)]
    gaps = []
    for pa, pb, pc, theta in product(ports, ports, ports, (.04, .08)):
        t0, w0 = excursion(pa, pb, pc, .11, theta)
        t1, w1 = excursion(pa, pb, pc, .39, theta)
        assert 2.30 < t0 < t1 < 2.94 and t1-t0 > 8e-6
        assert isclose(w0, w1, rel_tol=1e-14)
        gaps.append(t1-t0)
    print(f"{len(gaps)} extreme schedules. Smallest sampled cycle gap {min(gaps):.9f}.")
    p = sensor(model["NOMINAL"])
    times = [excursion(p, p, p, d, .05)[0] for d in (.1, .4)]
    print("Nominal cycle times:", *(f"{v:.10f}" for v in times))
    print(f"Mean {sum(times)/2:.10f}. Standard deviation {(times[1]-times[0])/2:.10f}.")
    # Only the most recent bits can be resolved by a floating point meter.
    def meter(word):
        y = 0.
        for bit in word:
            y = exp(-6*times[bit])*(1+y)
        return y
    print("Normalised FIRE meter on 01 and 10:", *(f"{meter(w):.12e}" for w in ((0,1),(1,0))))
    for n in range(1, 4):
        assert len({meter(w) for w in product((0,1), repeat=n)}) == 2**n


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
