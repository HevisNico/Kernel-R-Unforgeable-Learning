"""Two nominal Kernel R cells. A fixed read, erase and check sequence.

Python 3.10+ standard library. The equalities use the analytic argument in
read-once.tex. This program integrates piecewise work directly. It never uses
rounding as a proof of equality. See read_bounds.py for rational enclosures.
"""
from itertools import product
from math import asinh, exp, expm1, fsum, log, log1p
from pathlib import Path
from runpy import run_path

model = run_path(str(Path(__file__).with_name("first_cell.py")))
a, M, lm, ls, le = (model[k] for k in ("A", "M", "LM", "LS", "LE"))
h, cross, Term = (model[k] for k in ("h", "crossing", "Term"))
H, L, G = 4., .3*exp(2.4), 1.2*exp(.6)
f, g = cross(0., H), cross(0., L)
logdrop = log(2.5)
mu = .02+1/lm-.08
cap_age = -log1p(-log(H/L)/.8)/le
beta = .22*(g-f)/(L*(-expm1(-a*g))-H*(-expm1(-a*f)))-.2
w = 1.04
s = 1+(f+g)/2-w+(logdrop-.2*(w-mu))/beta


def integral(rate, width):
    return expm1(rate*width)/rate if rate else width


def reopen(t, b):
    # Both later MARKs are complete before reopening. No b clipping here.
    return (logdrop+b*(1+t)+.2*(s+mu))/(b+.2)


def main_moment(gain, t):
    return (gain*a*integral(10-a, t)+a*exp(10*t)*integral(10-a, 1)
            +.11*(exp(10*reopen(t, beta))-exp(10*(1+t))))


cost = .8*le*exp(11)*integral(10-le, cap_age)
delta = asinh((main_moment(L, g)-main_moment(H, f))/(2*exp(10*s)*cost))/10


def aux(time):
    return [Term(time,time+.02,M*a,a), Term(time+.02,time+.04,lm,lm),
            Term(time+.04,time+1.10,.8*ls,ls), Term(time+1.10,time+1.25,.1*le,le)]


def direct(bit, half_gap=delta, initial_deficit=.05):
    """The first probe names the high (0) or low (1) port. Time origin at query."""
    gain = (H,L)[bit]
    t = cross(0., gain)
    p, q = s-half_gap, s+half_gap
    assert max(1.25, 1+t) < p < q
    # Integrate the actual MARK motion up to a trial reopening time.
    def mark_area(u):
        z = max(0., min(.02, u-.02))
        return .5*(z+expm1(-lm*z)/lm)+.1*max(0.,u-.04)
    lo, hi = t+1, t+3
    for _ in range(60):
        r = (lo+hi)/2
        area = beta*(r-t-1)+mark_area(r-p)+mark_area(r-q)
        if area < logdrop:
            lo = r
        else:
            hi = r
    r = (lo+hi)/2
    assert abs(r-reopen(t, beta)) < 2e-14
    assert q+1 < r < p+1.10 and q+1.25 < 3
    moving = (q,p)[bit]  # the initially low side only
    terms = [Term(0,t,gain*a,a), Term(t,t+1,a,a), Term(t+1,r,1.1,0),
             *aux(0.), *aux(p), *aux(q), Term(p+.02,p+.04,.5*lm,lm),
             Term(q+.02,q+.04,.5*lm,lm),
             Term(moving+1.1,moving+1.1+cap_age,.8*le,le)]
    work = fsum(v.amplitude*integral(-v.rate,v.stop-v.start) for v in terms)
    deficit = fsum([initial_deficit*exp(-30), *(v.deficit(3.) for v in terms)])
    pump = work+initial_deficit-deficit
    assert abs(L*exp(.8*(1-exp(-le*cap_age)))-H) < 1e-14
    return t, r, work, deficit, pump


def preparation():
    for first in (0,1):
        gains = [.3,.3]
        excess, last = 0., -1.
        for t, ports in ((0.,(first,)), (6.,(0,1)), (14.,(0,1)), (22.,())):
            excess *= exp(-.5*(t-last-1))
            amp = sum(gains[j] for j in ports) if ports else 1.2
            assert model["peak"](excess, amp)[1] < 1
            excess = model["excess"](excess,amp,1)
            last = t
            for j in ports:
                gains[j] *= exp(.6)
        start = cross(excess*exp(-1.5),G)
        assert .25 < start < .46 and 26+start+1+logdrop/.08 < 42
        ell = cross(0.,G)
        b = .08
        for t, offset in ((42,9.30),(58,2.94)):
            delay = offset-ell
            lag = (logdrop-b*(delay-1)+.2*mu)/(b+.2)
            assert delay > 1 and t+offset+1.25 < t+16
            assert 1.043 < lag < 1.064
            assert abs(b*(delay+lag-1)+.2*(lag-mu)-logdrop) < 1e-14
            gains = [min(H,v*exp(.6)) for v in gains]
            b += .2
        assert gains[first] == H and abs(gains[1-first]-L) < 2e-15
    age = .02-log(.8+beta-.48)/lm
    u0, u1 = .25, .35
    for _ in range(60):
        mid = (u0+u1)/2
        if G*h(mid)+(H+L)*h(age) < .9:
            u0 = mid
        else:
            u1 = mid
    assert .02 < age < .04 and abs(.48+exp(-lm*(age-.02))-.8-beta) < 1e-15
    print(f"Preparation: common outer delay from t=74 {u1-age:.12f}, b {beta:.12f}.")


def spent():
    # Bound reopening using monotone Riemann sums during MARK, allowing
    # cap contact on later uses. The upper endpoint r has error below dt.
    for b in (beta+.2, beta+.4, 1.1):
        p, q = s-delta, s+delta
        def b_at(t):
            return min(1.1,b+sum(.5*(-expm1(-lm*max(0.,min(.02,t-v-.02)))) for v in (p,q)))
        start, stop = p+.02, q+.04
        dt = (stop-start)/2000
        area = b*(start-1-f)+dt*fsum(b_at(start+j*dt) for j in range(2000))
        r = stop+(logdrop-area)/b_at(stop)
        assert 2.027 < r-dt < r < 2.088
        late = sum(H*exp(-a*(r-v))*h(1+v-r)*exp(-.5*(2-v)) for v in (p,q))
        t = cross(late,G)
        assert .1 < t < .3
        print(f"Repeat b={b:.9f}: reopening near {r:.6f}, check FIRE age near {t:.6f}.")


def check():
    preparation()
    print(f"Fixed probe offsets: 0, {s-delta:.12f}, {s+delta:.12f}, 3.")
    print("Pump example uses a common initial deficit 0.05. Equality holds for any common admissible value.")
    print("Side   FIRE age       Reopen         Work         Deficit(3)    Pump")
    rows = [direct(j) for j in range(2)]
    for name,row in zip("HL",rows):
        print(name, *(f"{v:14.11f}" for v in row))
    for D in (0., .05, 24.2):
        assert all(abs(x-y) < 1e-12 for x,y in zip(direct(0,delta,D)[2:],direct(1,delta,D)[2:]))
    ell = cross(0.,G)
    assert .45 < ell < .46
    print(f"Fresh check FIRE age {ell:.12f}.")
    outputs = {}
    for x,y,c,d in product(range(2),repeat=4):
        dates = rows[x^c][0], rows[y^d][0]
        outputs.setdefault((c,d,x^y),set()).add(abs(dates[0]-dates[1]))
        assert (int(dates[0] > .22)^c, int(dates[1] > .22)^d) == (x,y)
        for e1,e2 in product((-.01,.01),repeat=2):
            left, right = dates[0]+e1, dates[1]+e2
            assert (int(abs(left-right) > .026)^c^d) == (x^y)
    for c,d in product(range(2),repeat=2):
        assert len(outputs[c,d,0]) == len(outputs[c,d,1]) == 1
        assert outputs[c,d,0].isdisjoint(outputs[c,d,1])
    print("16 history/challenge pairs, all four timestamp-error corners each.")
    print("Matched cells: labelled dates identify both ports. One absolute gap per parity and challenge.")
    spent()
    for change in (-1e-6,1e-6):
        gap = direct(0,delta+change)[3]-direct(1,delta+change)[3]
        assert abs(gap)>1e-10
        print(f"Half-gap error {change:+.0e}: signed deficit difference {gap:+.9e}.")
    assert 1.25 < 1+f+logdrop/beta and .04 < f < g < 1.1
    print("Aborted test: the first pulse alone preserves the gains.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
