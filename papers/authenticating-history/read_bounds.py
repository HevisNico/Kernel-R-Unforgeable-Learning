"""Rational enclosures for the nominal test in read-once.tex.

Python 3.10+ standard library. All inequalities use fractions with outward
rounding, including analytic brackets for the implicit crossing dates.
"""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("guard_bounds.py")))
SCALE = 10**30


class Box:
    def __init__(self, lo, hi=None):
        lo, hi = Q(lo), Q(hi if hi is not None else lo)
        assert lo <= hi
        self.lo = Q((lo*SCALE)//1, SCALE)
        self.hi = Q(-((-hi*SCALE)//1), SCALE)

    def __add__(self, y):
        y = box(y)
        return Box(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-box(y))

    def __rsub__(self, y):
        return box(y) + (-self)

    def __mul__(self, y):
        y = box(y)
        products = [a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return Box(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        assert y.lo*y.hi > 0
        return self * Box(1/y.hi,1/y.lo)

    def __rtruediv__(self, y):
        return box(y)/self

    def inside(self, lo, hi):
        assert Q(lo) < self.lo <= self.hi < Q(hi), (lo,hi,self.lo,self.hi)


def box(x):
    return x if isinstance(x,Box) else Box(x)


@lru_cache(None)
def endpoint(x):
    if x < 0:
        return 1/endpoint(-x)
    # Reduce the exponent before summing the rational Taylor bounds.
    if x > 2:
        y = endpoint(x/2)
        return y*y
    return Box(*base["exp_bounds"](x))


def exp(x):
    x = box(x)
    return Box(endpoint(x.lo).lo,endpoint(x.hi).hi)


def root(fn, lo, hi):
    # All callers establish strict increase analytically on the bracket.
    assert fn(Box(lo)).hi < 0 < fn(Box(hi)).lo, (lo,hi)
    return Box(lo,hi)


a = 2*Box(*base["log_bounds"](2))
mark_log = Box(*base["log_bounds"]("1.25"))
lm, le = mark_log*50, a/Box(".15")
D = mark_log+a/2
mu = 1/lm-Box(".06")
H, L, G = Box(4), Box(".3")*exp("2.4"), Box("1.2")*exp(".6")


def h(t):
    t = box(t)
    return a/(a-Box(".5"))*(exp(-t/2)-exp(-a*t))


def prepare():
    # h increases up to age 1. Leak from a previous pulse only reduces q.
    assert exp(a-Box(".5")).hi < (2*a).lo
    q = Box(0)
    for gain, idle in ((Box(".3"),0), (Box(".3")*(1+exp(".6")),5),
                       (Box(".3")*(exp(".6")+exp("1.2")),7), (Box("1.2"),7)):
        q = q*exp(-Q(idle,2))+gain*h(1)
        assert q.hi < Q(".9")
    assert (q*exp("-1.5")+G*h(".25")).hi < Q(".9") < (G*h(".46")).lo
    assert (1+D/Box(".08")).hi < 13
    assert (G*h(".45")).hi < Q(".9")
    for b,offset in ((".08","9.30"),(".28","2.94")):
        v = Box(offset)-Box(".45",".46")
        lag = (D-Box(b)*(v-1)+Box(".2")*mu)/(Box(b)+Box(".2"))
        v.inside(1,9)
        lag.inside("1.043","1.064")
    assert (Box(".3")*exp("2.4")).hi < 4 < (Box(".3")*exp(3)).lo
    assert G.hi < 4
    M = Box(".975")/h(".02")
    assert ((13+3*M)*a+Box("1.1")+Box("4.5")*lm+Box("2.4")*le).hi < 241


def check():
    prepare()
    f = root(lambda t: H*h(t)-Box(".9"),".19479432024673",".19479432024674")
    g = root(lambda t: L*h(t)-Box(".9"),".24741893174601",".24741893174602")
    gap = g-f
    gap.inside(".0526",".0527")
    u = L*(1-exp(-a*g))-H*(1-exp(-a*f))
    u.inside(".01359",".01360")
    b = Box(".22")*gap/u-Box(".2")
    b.inside(".65184129",".65184131")
    age = root(lambda t: Box(".8")+b-Box(".48")-exp(-lm*(t-Box(".02"))),
               ".02256003",".02256004")
    centre = root(lambda t: G*h(t)+(H+L)*h(age)-Box(".9"),".29340",".29342")
    (centre-age).inside(".27083",".27087")
    assert (G*h(".271")).hi < Q(".9")
    print("Preparation verified. 0.65184129 < b < 0.65184131.")
    w = Box("1.04")
    s = 1+(f+g)/2-w+(D-Box(".2")*(w-mu))/b
    s.inside("1.27679726","1.27679728")

    def reopening(t, beta):
        return (D+beta*(1+t)+Box(".2")*(s+mu))/(beta+Box(".2"))

    def integral(rate, width):
        return (exp(rate*width)-1)/rate

    def J(v, t):
        return (v*a*integral(10-a,t)+a*exp(10*t)*integral(10-a,1)
                +Box(".11")*(exp(10*reopening(t,b))-exp(10*(1+t))))

    z = root(lambda t: L*exp(Box(".8")*(1-exp(-le*t)))-4,".02938670713",".02938670714")
    cost = Box(".8")*le*exp(11)*integral(10-le,z)
    diff = J(L,g)-J(H,f)
    assert diff.lo > 0
    d = root(lambda t: cost*exp(10*s)*(exp(10*t)-exp(-10*t))-diff,
             ".00556680",".00556683")
    p, q = s-d, s+d
    p.inside("1.27123","1.27124")
    q.inside("1.28236","1.28237")
    early, late = reopening(f,b), reopening(g,b)
    early.inside("2.29666","2.29667")
    late.inside("2.33693","2.33694")
    assert p.lo > max(1+g.hi,Q("1.25"))
    assert q.hi+1 < early.lo < late.hi < p.lo+Q("1.1")
    assert q.hi+Q("1.25") < 3
    print("All erase windows verified. 0.00556680 < half-gap < 0.00556683.")
    # Monotonicity in b bounds all repeats between these reopenings.
    fastest, slowest = 1+f+D/Box("1.1"), reopening(f,b+Box(".2"))
    assert Q("2.027") < fastest.lo < slowest.hi < Q("2.088")
    assert (b+Box(".4")).hi < Q("1.1")
    # Remaining durations lie in (.183,.256). Peak and residual use
    # monotonicity of h and of the incoming waveform in remaining length.
    lower = 8*exp(-a*Box(".817"))*h(".183")*exp("-.365")
    upper = 8*exp(-a*Box(".744"))*h(".256")
    assert lower.lo > Q(".35") and upper.hi < Q(".8") < Q(".9")
    assert (upper*exp("-.358")).hi < Q(".58")
    assert (Box(".58")+G*h(".10")).hi < Q(".9")
    assert (Box(".35")*exp("-.15")+G*h(".30")).lo > Q(".9")
    print("Repeat guards verified. Central check age in (.10,.30) versus (.45,.46).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
