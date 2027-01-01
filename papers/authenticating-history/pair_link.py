"""Two cells exchange FIRE pulses. See read-once.tex.

Rational inequalities apply over the stated box. Numerical controls use
nominal inputs and integrate the entire work profile up to time three.
Python 3.10+ standard library. No recorded or private inputs.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, fsum
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

HERE = Path(__file__).parent
b = SimpleNamespace(**run_path(str(HERE/"read_bounds.py")))
m = SimpleNamespace(**run_path(str(HERE/"read_once.py")))
Box = b.Box


def certify():
    b.prepare()
    # Independent per-port factors. No equality of the two outer ports.
    lo, hi = Q(".997"), Q("1.003")
    M = Box(".975")/b.h(".02")
    assert (hi*M*b.h(".019")).hi < Q(".975") < (lo*M*b.h(".021")).lo
    assert Q(".021")+Q(".02")/lo < Q(".042")
    assert Q(".019")+Q("1.08")/hi > Q("1.095")
    assert Q(".021")+Q("1.23")/lo < Q("1.255")
    W = ((12*hi+3*hi*M+1)*b.a+Box("1.1")
         +Box("4.5")*hi*b.lm+Box("2.4")*hi*b.le)
    assert W.hi < 242
    assert b.G.hi < 4*lo
    assert b.L.hi < 4*lo < 4*hi < (Box(".3")*b.exp(3)).lo
    assert (b.L*b.exp(".6")).lo > 4*hi
    mark = Box(".019",".042")
    # Two equal-arrival pair lessons. Their sensor MARK centres need not agree.
    for rate, start in ((".08","9.30"),(".28","2.94")):
        v = Box(start)-Box(".45",".46")
        assert v.lo > 1
        lag = (b.D-Box(rate)*(v-1)+Box(".2")*mark)/(Box(rate)+Box(".2"))
        lag.inside("1.043","1.064")
    assert (4*hi*b.h(".194")).hi < Q(".9") < (4*lo*b.h(".196")).lo
    assert (b.L*b.h(".247")).hi < Q(".9") < (b.L*b.h(".248")).lo
    # In each cell v is the received echo time, relative to its own FIRE.
    link = Box("1.440","1.444")
    v = link+Box("-.054",".054")
    assert v.lo > 1 and v.lo+Q(".194") > Q("1.255")
    lag = (b.D-Box(".48")*(v-1)+Box(".2")*mark)/Box(".68")
    lag.inside("1.001","1.088")
    assert Q(".248")+link.hi+Q("1.255") < 3
    # Later uses have both gains high. The slowest reopening has b=.68.
    repeat_v = link+Box("-.002",".002")
    slow = (b.D-Box(".68")*(repeat_v-1)+Box(".2")*mark)/Box(".88")
    assert slow.hi < Q(".713")
    assert (1+b.D/Box("1.1")-repeat_v).lo > Q(".38")
    peak = 8*lo*b.exp(-b.a*Box(".713"))*b.h(".287")
    assert peak.lo > Q(".903")
    assert Q(".196")+link.hi+1 < Q("2.65")
    # First FIRE separated with +/- .010 time error per cell.
    assert Q(".002") + Q(".020") < Q(".026") < Q(".051") - Q(".020")
    print("Independent 0.3% box verified. Both training lags in (1.043,1.064).")
    print("First exchange: reopening lag in (1.001,1.088). Echo expires before admission.")
    print("Spent exchange: reopening lag below 0.713. Excess at expiry would exceed 0.903.")


def trial(side, other, delay, spent=False):
    """Nominal side. Return first FIRE, second FIRE if present and fresh D(3)."""
    gain = m.H if spent or side == 0 else m.L
    f = m.cross(0.,gain)
    peer = m.f if spent or other == 0 else m.g
    t = peer+delay
    b0 = .68 if spent else .48
    r = (m.logdrop+b0*(1+f)+.2*(t+m.mu))/(b0+.2)
    if spent:
        residual = 2*m.H*exp(-m.a*(r-t))
        age = m.cross(0.,residual)
        assert age is not None and 0 < age < t+1-r
        return f, r+age, None
    assert t+1 < r < t+1.1 and t+1.25 < 3
    T = m.Term
    terms = [T(0,f,gain*m.a,m.a), T(f,f+1,m.a,m.a), T(f+1,r,1.1,0),
             *m.aux(0.), *m.aux(t), *m.aux(t), T(t+.02,t+.04,m.lm,m.lm),
             T(t+1.1,t+1.1+m.cap_age,.8*m.le,m.le)]
    d = fsum(term.deficit(3.) for term in terms)
    # Omit the same exp(-30)*D(0) additive constant throughout.
    return f, None, d


def check():
    certify()
    print("Nominal link 1.442. A on both sides. Deficits omit common initial contribution.")
    print("History     FIRE left    FIRE right      D_left(3)       D_right(3)")
    for x,y in product(range(2),repeat=2):
        l, r = trial(x,y,1.442), trial(y,x,1.442)
        print(f"{'AB'[x]}{'AB'[y]}        {l[0]:11.8f}  {r[0]:11.8f}   {l[2]:.10e}  {r[2]:.10e}")
        assert l[1] is None and r[1] is None
        for c,d in product(range(2),repeat=2):
            for d1,d2 in product((1.440,1.444),repeat=2):
                left = trial(x^c,y^d,d1)
                right = trial(y^d,x^c,d2)
                for ex,ey in product((-.01,.01),repeat=2):
                    different = int(abs(left[0]+ex-right[0]-ey) > .026)
                    assert (different ^ c ^ d) == (x ^ y)
    assert abs(trial(0,0,1.442)[2]-trial(0,1,1.442)[2]) > 1e-6
    used = trial(0,0,1.442,True)
    print(f"Nominal second use, FIRE at {used[0]:.9f} and {used[1]:.9f}.")
    print("A surviving energy difference is present in the coupled experiment.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
