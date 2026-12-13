"""Finite-noise sensitivity calculation and optional amplified agreement.

All parameters here are hypothetical normalized model units. This is not a
noise estimate, a measured security level or a physical key generator.
"""
from fractions import Fraction as Q
from math import ceil, erf, expm1, factorial, hypot, log2, sqrt
from random import Random
from cells import need
import six

N=len(six.LINKS)*six.BITS


def ratio(coupling,sigma):
    need(0<=coupling<=1 and sigma>0,"observer assumptions")
    k=10*coupling
    scale=-expm1(-12*k)/2
    norm=hypot(4.8,4.8,7,14)
    operator=norm*(sqrt(24*k*k+5*scale*scale)+sqrt(5)*scale/expm1(10))
    return operator,erf(operator/(sigma*sqrt(2)))


def bound():
    # A deliberately loose all-rational check. c <= 6 k and k <= 10.
    b=Q("17.1")
    need(b*b>2*Q("4.8")**2+7**2+14**2,"work norm")
    need(sum(Q(10**j,factorial(j)) for j in range(11))>10_000,"tail")
    need(Q("14.3")**2>24+5*6**2 and Q("2.24")**2>5,"roots")
    need(b*(Q("14.3")+Q("2.24")*6/9999)*10 < 2500,"operator bound")
    rho=Q(2500,10**8)/Q(".01")
    need(rho==Q(1,400) and N*rho**17 < Q(1,2**128),"rational TV budget")
    print("PASS  For lambda <= 1e-8 and sigma >= 0.01 in the specified observation model")
    print("PASS  L < 2500 lambda for positive coupling, TV <= 72960 / 400^17 < 2^-128")
    print("Sensitivity only, sigma=0.01, columns lambda, L upper bound, rho upper bound, parity length")
    for lam in (1e-8,1e-6,1e-5,1e-4):
        L,v=ratio(lam,.01)
        m=ceil((128+log2(N))/-log2(v)) if v<1 else "unresolved at this precision"
        print(format(lam,'.3g'),format(L,'.6g'),format(v,'.7g'),m)


def replay(m=17):
    # 17 independent synthetic batches for each edge. No waveform noise
    # sampling is needed or used to assert the analytic TV guarantee.
    rng=Random(17012026)
    totals=[]
    material={}
    for e in six.LINKS:
        hw=six.acquire_device(*e)
        copies=[]
        for _ in range(m):
            tapes=six.draw(rng.getrandbits)
            keep,view=six.transcript(hw,tapes)
            pos=six.selected(keep)
            copies.append(six.read(tapes,pos))
            totals.append(keep.bit_count())
        material[e]=six.derive(six.add(*copies))
    key,board,lab=six.agree(material)
    need(len(six.tags(material,board))==60 and len(key)==32,"amplified agreement")
    print("PASS  17-way parity inserted before field projection, all six results agree")
    print("Synthetic paired blocks =",len(totals)*six.BLOCKS,"minimum passes per batch =",min(totals))
    # A counterexample if the measurement independence/noise model is discarded.
    # Give an observer only the parity of 3 independent inputs.
    counts={}
    for v in range(8):
        out=v.bit_count()%2
        for bit in range(3):
            idx=out,bit,(v>>bit)&1
            counts[idx]=counts.get(idx,0)+1
    need(len(counts)==12 and set(counts.values())=={2},"parity witness")
    print("CONTROL  An observer can know parity exactly despite fair individual marginals")


if __name__=="__main__":
    bound()
    replay()
