"""Steady slots of a four-cell agreement link. All dates in model units.

Analytic work integrals for the pump-pause variant in the research note.
The slot origins below precede the receiver's local time origin by one.
This is a numerical research fixture, never a production secret source.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import exp, expm1, log, fsum
from typing import NamedTuple

a = log(4)
SLOW = log(2.5)/1.1
SLOT = 12.
PHASES = tuple(product((0, 1), repeat=2))


def need(condition, why):
    if not condition:
        raise ArithmeticError(why)


def h(u):
    return a/(a-.5)*(exp(-u/2)-exp(-a*u))


def first(fun, lo, hi):
    need(fun(lo) < 0 < fun(hi), "crossing bracket")
    for _ in range(56):
        x = (lo+hi)/2
        if fun(x) < 0:
            lo = x
        else:
            hi = x
    return (lo+hi)/2


class Piece(NamedTuple):
    start: float
    end: float
    amp: float
    rate: float

    def integral(self, k=0., until=SLOT):
        """Work weighted by exp(-k*(until-t)) up to 'until'."""
        if until <= self.start:
            return 0.
        dt = min(until,self.end)-self.start
        z = k-self.rate
        return (self.amp*exp(-k*(until-self.start)) *
                (expm1(z*dt)/z if z else dt))


def load(pieces, k=0., until=SLOT):
    return fsum(x.integral(k,until) for x in pieces)


@dataclass(frozen=True)
class Sensor:
    M: float
    mark: float
    lm: float
    ls: float
    le: float

    def drain(self, t):
        p = t+self.mark
        q = p+log(1.25)/self.lm
        r = q+log(8)/self.ls
        z = r+a/self.le
        need(r>t+1.095 and z<t+1.26, "sensor cycle")
        return [Piece(t,p,self.M*a,a), Piece(p,q,self.lm,self.lm),
                Piece(q,r,.8*self.ls,self.ls), Piece(r,z,.1*self.le,self.le)]


@lru_cache(maxsize=None)
def sensor(m,l,s,e):
    M = (.975/h(.02))*(1+.003*m)
    mark = first(lambda u: M*h(u)-.975, .019, .021)
    return Sensor(M,mark,log(1.25)/.02*(1+.003*l),
                  log(8)/1.06*(1+.003*s),a/.15*(1+.003*e))


def protected(f):
    return [Piece(f,f+1,a,a), Piece(f+1,f+1+SLOW,1.1,0.)]


def gain(index,base):
    return base*exp(.00001*(9*index if index>0 else index))


def pilot(index):
    G = gain(index,1.2*exp(.6))
    return G,first(lambda u: G*h(u)-.9,.451,.452)


def transmit(index, t, delay):
    G,f = pilot(index)
    z = sensor(index,-index,index,-index).drain(t)
    z += [Piece(t,t+f,G*a,a)]+protected(t+f)
    return t+f+delay,z


def stage_gate(f, skews, clocks):
    k,x,y = skews
    d1,d2,t1,t2 = clocks
    G,c = pilot(k)
    X,Y = (4*(1+.003*j) for j in (x,y))
    l,r = f+d1,f+d2
    P = t1+c
    if l < P:
        P = first(lambda u: G*h(u-t1)+X*h(u-l)-.9,l,P)
    reopen = P+1+SLOW
    need(l+1 < reopen < t2 and r < reopen and r+1<t2, "gate timing")
    w = sensor(k,-k,k,-k).drain(t1)+sensor(k,-k,k,-k).drain(t2)
    w += sensor(x,x,-x,x).drain(l)+sensor(y,-y,y,y).drain(r)
    w += [Piece(t1,P,G*a,a)]+protected(P)
    if l<P:
        w.append(Piece(l,P,X*a,a))
    Q = t2+c
    if r+1>reopen:
        tail = Y*exp(-a*(reopen-r))
        extra = tail*h(r+1-reopen)*exp(-(t2-r-1)/2)
        Q = t2+first(lambda u: extra*exp(-u/2)+G*h(u)-.9,.2,.452)
        w.append(Piece(reopen,r+1,tail*a,a))
    w += [Piece(t2,Q,G*a,a)]+protected(Q)
    return (P,Q),w


def decode(pair):
    # The receiver and gate origins are at physical slot date 1.
    return 0 if pair[0]<1.88 else 2 if pair[1]<4.343 else 1


class Profile(NamedTuple):
    public: tuple
    internal: float
    parts: tuple
    costs: tuple


def slot(bits, device=(1,-1,-1,1,1,-1,1),
         tx_delay=(.01,.03), clocks=(.01,.669,1.45,3.90),
         commands=(.75,1.14), perturb=(0.,0.)):
    """Two private triggers, two private routes and one public emitter."""
    a0,b0,i,j,k,x,y = device
    u,A = transmit(a0,commands[bits[0]]+perturb[0],tx_delay[0])
    v,B = transmit(b0,commands[bits[1]]+perturb[1],tx_delay[1])
    for bit,t in zip(bits,(u,v)):
        lo,hi = ((1.14,1.30),(1.57,1.64))[bit]
        need(lo<=t<=hi, "arrival window")
    ga,gb = [gain(which,.3*exp(1.2)) for which in (i,j)]
    f = first(lambda t: ga*h(t-u)+gb*h(t-v)-.9,max(u,v),min(u,v)+1)
    R = sensor(i,-i,i,i).drain(u)+sensor(j,-j,j,j).drain(v)
    R += [Piece(u,f,ga*a,a),Piece(v,f,gb*a,a)]+protected(f)
    public,G = stage_gate(f,(k,x,y),clocks)
    need(decode(public)==sum(bits),"public classification")
    parts = (A,B,R,G)
    costs = tuple(load(p) for p in parts)
    need(all(0<w<b for w,b in zip(costs,(4.8,4.8,7,14))),"work bound")
    need(all(0 <= z.start < z.end < 6.2 for p in parts for z in p),"slot span")
    return Profile(public,f,parts,costs)


def table(device=None):
    rows = {b: slot(b) if device is None else slot(b,device) for b in PHASES}
    need(rows[0,1].public == rows[1,0].public, "same entire public output")
    return rows


def block_view(U,V):
    # These are the firing times in each slot and the four increments
    # to the initial deficits. The latter determine the whole recharge.
    return U.public,V.public,tuple(x+y for x,y in zip(U.costs,V.costs))


def release(phase1,phase2,initial=(.5,.4,.3,.2),coupling=0.):
    """Four deficits when the regular pump reconnects. Zero is ideal isolation."""
    k = 10*coupling
    scale = exp(-k*SLOT)
    return tuple((d*scale+load(w,k))*scale+load(z,k)
                 for d,w,z in zip(initial,phase1.parts,phase2.parts))
