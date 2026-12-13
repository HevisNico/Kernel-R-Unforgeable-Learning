"""Small independent check of the memory term in the observation proof.

The meter uses unit-norm integrals on disjoint time bins of each pump.
This program checks the signal before measurement noise is added.
"""
from itertools import product
from math import exp, fsum, sqrt
from cells import table, load, need
from bounded import ratio

BINS = (0.,.75,1.14,1.45,1.65,2.1,3.,4.,5.,6.2,12.)
REFILL = (0.,.01,.05,.1,.25,.5,1.)


def observe(word,coupling):
    pre=table()
    u,v=pre[0,1],pre[1,0]
    state=[.15,.22,.35,.41]
    z=[]
    for b in word:
        for slot in ((u,v) if b else (v,u)):
            for i,parts in enumerate(slot.parts):
                k=10*coupling
                y=state[i]
                last=z0=0.
                for t in BINS[1:]:
                    d=y*exp(-k*t)+load(parts,k,t)
                    # Integrate D'=W-P instead of sampling at the endpoints.
                    cumulative=load(parts,0.,t)+y-d
                    z.append((cumulative-z0)/sqrt(t-last))
                    last,z0=t,cumulative
                state[i]=d
        for i,y in enumerate(state):
            for l,r in zip(REFILL,REFILL[1:]):
                z.append(y*(exp(-10*l)-exp(-10*r))/sqrt(r-l))
            state[i]=y*exp(-10)
    return z


def check(lam):
    size=5
    words=list(product((0,1),repeat=size))
    outputs=[observe(bits,lam) for bits in words]
    columns=list(zip(*outputs))
    bias=[fsum(v)/len(v) for v in columns]
    B=[[fsum(y*(2*w[j]-1) for y,w in zip(v,words))/len(v) for j in range(size)]
       for v in columns]
    worst=max(abs(y0-c-fsum(q*(2*b-1) for q,b in zip(row,w)))
              for w,out in zip(words,outputs) for y0,c,row in zip(out,bias,B))
    need(worst<2e-12,"linearity with carried reserves")
    # Standard matrix norm bound. This is separate from the analytic bound.
    rowmax=max(fsum(map(abs,row)) for row in B)
    colmax=max(fsum(map(abs,col)) for col in zip(*B))
    estimate=sqrt(rowmax*colmax)
    L,_=ratio(lam,.01)
    need(estimate<L+2e-12,"coefficient norm")
    print("lambda",format(lam,'.3g'),"matrix bound",format(estimate,'.6g'),
          "analytic bound",format(L,'.6g'),"affine residual",format(worst,'.3g'))


if __name__=="__main__":
    for coupling in (0.,1e-8,1e-6,1e-5):
        check(coupling)
    print("PASS  All 32 five-block sign vectors at four couplings, four separate pump records")
