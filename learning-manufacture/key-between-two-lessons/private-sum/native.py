"""Steady slots of the two-cell Kernel R sum. No production secrets.

The equations here use actual time, threshold crossings and work components.
They solve this wiring under the guards in the note, not arbitrary networks.
"""
from functools import lru_cache
from typing import NamedTuple
from mpmath import mp
from guards import require

mp.dps = 90
n, exp, log = mp.mpf, mp.exp, mp.log
a = log(4)
SLOW = log(n("2.5")) / n("1.1")
ZERO, ONE, LIMIT = n(0), n(1), n(".9")
TOL = n("1e-72")


def h(t):
    return a/(a-n(".5"))*(exp(-t/2)-exp(-a*t))


def root(f, seed):
    x = mp.findroot(f, seed, tol=n("1e-82"), verify=True)
    require(abs(f(x)) < TOL, "unresolved scalar root")
    return x


class Segment(NamedTuple):
    start: object
    stop: object
    peak: object
    rate: object

    def shift(self, t):
        return Segment(t+self.start, t+self.stop, self.peak, self.rate)


def offset(parts, t):
    return [s.shift(t) for s in parts]


class Port(NamedTuple):
    gain: object
    parts: tuple
    M: object


@lru_cache(maxsize=None)
def sensor(m, l, s, e):
    """Protected cycle with no movement of gains or recovery."""
    k = lambda x: 1+n(".003")*x
    M = n(".975")/h(n(".02"))*k(m)
    lm = log(n("1.25"))/n(".02")*k(l)
    ls = log(8)/n("1.06")*k(s)
    le = a/n(".15")*k(e)
    t = root(lambda u: M*h(u)-n(".975"), n(".02"))
    v = t + log(n("1.25"))/lm
    w = v + log(8)/ls
    y = w + log(4)/le
    require(n(".019") < t < v < n(".042") and n("1.095") < w < y < n("1.26"), "sensor")
    return ((Segment(ZERO,t,M*a,a), Segment(t,v,lm,lm),
             Segment(v,w,n(".8")*ls,ls), Segment(w,y,n(".1")*le,le)), M)


@lru_cache(maxsize=None)
def outer(index=0, m=0, l=0, s=0, e=0):
    """Receiver outer gain. Index -1 or +1 selects the full log-offset bounds."""
    gain = n(".3")*exp(n("1.2")+n(".00001")*(index if index <= 0 else 9*index))
    return Port(gain, *sensor(m, l, s, e))


@lru_cache(maxsize=None)
def gate(c=0, x=0, y=0):
    """Middle gain offset and independent cap choices for the two side ports."""
    central = n("1.2")*exp(n(".6")+n(".00001")*(c if c <= 0 else 9*c))
    return (Port(central,*sensor(c,-c,c,-c)),
            Port(4*(1+n(".003")*x),*sensor(x,x,-x,x)),
            Port(4*(1+n(".003")*y),*sensor(y,-y,y,y)))


def protected(f):
    return [Segment(f,f+1,a,a), Segment(f+1,f+1+SLOW,n("1.1"),ZERO)]


def drive(p, t, f):
    require(n(".042") < f-t < 1, "wrong drive interval")
    return Segment(t,f,p.gain*a,a)


def deficit(parts, end, initial=n(25)):
    """Integrate 100-E forward on the union of the work segment boundaries."""
    require(all(0 <= s < t <= end for s,t,_,_ in parts), "bad segment")
    dates = sorted({ZERO, end} | {u for p in parts for u in p[:2]})
    y = initial
    for l, r in zip(dates, dates[1:]):
        dt = r-l
        pump = exp(-10*dt)
        y *= pump
        for s,t,B,k in parts:
            if s <= l < t:
                y += B*exp(-k*(l-s))*(exp(-k*dt)-pump)/(10-k)
        require(0 <= y <= 50, "power gate")
    return y


def receiver(left, right, ta, tb):
    """First crossing of the sum of two READY responses."""
    def excess(t):
        return left.gain*h(t-ta)+right.gain*h(t-tb)-LIMIT
    f = root(excess, (ta+tb)/2+n(".53"))
    require(max(ta,tb)+n(".042") < f < min(ta,tb)+1, "receiver crossing")
    parts = offset(left.parts, ta)+offset(right.parts, tb)
    parts += [drive(left, ta, f), drive(right, tb, f)] + protected(f)
    return f, parts


DEFAULT = (n(".01"),n(".669"),n(".45"),n("2.90"))


def public_stage(ports, f, clocks=DEFAULT):
    """Only this cell's output leaves the pair. Both routes always deliver."""
    mid, first, second = ports
    da, db, t1, t2 = clocks
    x, y = f+da, f+db
    ref = root(lambda t: mid.gain*h(t)-LIMIT, n(".4515"))
    f1 = t1+ref
    if x < f1:
        f1 = root(lambda t: mid.gain*h(t-t1)+first.gain*h(t-x)-LIMIT, x+n(".02"))
        require(x < f1 < y, "first advance")
    r = f1+1+SLOW
    require(x+1 < r and y < r < t2 and y+1 < t2, "gate schedule")
    parts = offset(mid.parts, t1)+offset(mid.parts, t2)
    parts += offset(first.parts,x)+offset(second.parts,y)
    parts += [drive(mid,t1,f1)] + protected(f1)
    if f1 > x:
        # A capped side may fire the gate before its MARK is over.
        parts.append(Segment(x,f1,first.gain*a,a))
    residual = ZERO
    if y+1 > r:
        # The delayed copy is admitted only after reopening, at its true age.
        tail = second.gain*exp(-a*(r-y))
        residual = tail*h(y+1-r)*exp(-(t2-y-1)/2)
        parts.append(Segment(r,y+1,tail*a,a))
    f2 = t2 + (ref if residual == 0 else root(
        lambda t: mid.gain*h(t)+residual*exp(-t/2)-LIMIT, n(".4")))
    require(t2+n(".2") < f2 < t2+n(".452"), "second advance")
    parts += [drive(mid,t2,f2)]+protected(f2)
    return (f1,f2), parts


def decode(output):
    f1, f2 = output
    return 0 if f1 < n(".88") else 2 if f2 < n("3.343") else 1


@lru_cache(maxsize=None)
def moment(p):
    return sum(B*exp(10*s)*mp.expm1((10-k)*(t-s))/(10-k)
               for s,t,B,k in p.parts)


def weighted(p, age):
    return moment(p)*exp(-10*age)+p.gain*a/(10-a)*(exp(-a*age)-exp(-10*age))


@lru_cache(maxsize=None)
def calibrate(left, right):
    """Solve the mixed-case intersections. Existence is proved in the note."""
    alpha = n(".78")
    beta = root(lambda x: left.gain*h(alpha)+right.gain*h(x)-LIMIT, n(".388"))
    target = weighted(left,alpha)+weighted(right,beta)

    def equations(u, v):
        return (right.gain*h(u)+left.gain*h(v)-LIMIT,
                (weighted(right,u)+weighted(left,v))/target-1)

    u, v = mp.findroot(equations, (alpha, beta), tol=n("1e-82"), verify=True)
    require(n(".70") < u < n(".86") and n(".365") < v < n(".422"), "calibration bounds")
    require(max(abs(z) for z in equations(u,v)) < TOL, "calibration residual")
    return (1-alpha,1-v), (1-u,1-beta)


def profile(port):
    """Jump in work at a solitary input arrival to the resting receiver."""
    return (port.M+port.gain)*a
