"""Finite check of the coefficient bound with unequal rates and shifted starts."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from math import exp, fsum, sqrt
import sys


def main(base):
    p=base/"cells.py"
    if sha256(p.read_bytes()).hexdigest()!="9923aec77ca892e8ff439d77338c60b3e116cdb8e85e606254e8858000972c3d":
        raise ValueError("Reference mismatch")
    sys.path.insert(0,str(base.resolve()))
    from cells import load,table
    dev=table()
    rates=(4e-7,1e-7,3.8e-7,3e-7)
    def observe(word):
        y=[.4,.1,.6,.95]
        obs=[]
        for j,sign in enumerate(word):
            s=.01*(-1)**j
            times=(0.,12+s,24-s,36+s,48.)
            u,v=dev[0,1],dev[1,0]
            pattern=(u,v,v,u) if sign>0 else (v,u,u,v)
            for m,slot in enumerate(pattern):
                for i,parts in enumerate(slot.parts):
                    k=rates[i]
                    last=old=0.
                    for t in (.75,1.14,1.45,1.7,2.1,2.78,4.,5.,6.2,times[m+1]-times[m]):
                        d=y[i]*exp(-k*t)+load(parts,k,t)
                        integral=load(parts,0,t)+y[i]-d
                        obs.append((integral-old)/sqrt(t-last))
                        old,last=integral,t
                    y[i]=d
            for i in range(4):
                t0=0.
                for t in (.01,.05,.1,.25,.5,1.,2.,3.):
                    obs.append(y[i]*(exp(-10*t0)-exp(-10*t))/sqrt(t-t0))
                    t0=t
                y[i]*=exp(-30)
                assert round(y[i]*2**32)==0
        return obs
    words=list(product((-1,1),repeat=5))
    outputs=[observe(w) for w in words]
    columns=list(zip(*outputs))
    mean=[fsum(v)/len(v) for v in columns]
    rows=[[fsum(y*w[j] for y,w in zip(v,words))/len(v) for j in range(5)] for v in columns]
    err=max(abs(y-a-fsum(f*b for f,b in zip(row,w))) for w,out in zip(words,outputs)
            for y,a,row in zip(out,mean,rows))
    fro=sqrt(fsum(x*x for row in rows for x in row))
    assert err<1e-11 and 0<fro<2.4e-5
    print("PASS  All 32 five-block sign assignments, 4 distinct rates, 3 shifted starts per block")
    print("PASS  All release readings rounded to the same grid value, at all five releases")
    print("Affine reconstruction error",format(err,".3g"),"finite matrix Frobenius norm",format(fro,".6g"))
    print("CONTROL  Noiseless live measurements differ. The analytic result requires a noisy channel.")


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Pass the trusted reservoir-pairs folder with assertions enabled")
    main(Path(sys.argv[1]))
