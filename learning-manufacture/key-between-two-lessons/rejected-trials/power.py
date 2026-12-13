"""Finite integration check of the four-slot supply estimate on the pinned model.

This tests the deterministic part of the channel. The noise floor is hypothetical.
"""
from itertools import product
from math import exp, expm1, fsum, sqrt
from pathlib import Path
import sys
from trials import reference
from link import need

K=0.0004


def weights(cells):
    # All port sign choices in the same grid used by the delayed-contact test.
    worst=0.
    biggest=0.
    min_gap=1.
    count=0
    for device in product((-1,1), repeat=7):
        hw=cells.table(device)
        u,v=hw[0,1],hw[1,0]
        delta=[abs(x-y) for x,y in zip(u.costs,v.costs)]
        need(max(delta[0],delta[1],delta[3])<1e-12 and delta[2]<.408,"work differences")
        biggest=max(biggest,delta[2])
        for rates in ((K,)*4,(K/2,K,0.,K/4)):
            first=[cells.load(w,k,6.2) for w,k in zip(u.parts,rates)]
            other=[cells.load(w,k,6.2) for w,k in zip(v.parts,rates)]
            for j in product((-.01,.01),repeat=3):
                dates=(0.,12+j[0],24+j[1],36+j[2])
                def end(i,bit):
                    reserve=.31
                    start=0.
                    k=rates[i]
                    for t,z in zip(dates,(bit,1-bit,1-bit,bit)):
                        reserve=reserve*exp(-k*(t+6.2-start))+(other if z else first)[i]
                        start=t+6.2
                    return reserve*exp(-k*(48-start))
                gaps=[]
                for i,k in enumerate(rates):
                    a,b=end(i,0),end(i,1)
                    need(max(a,b)*exp(-30)<2**-33,"terminal rounding")
                    # Evaluate the signed kernel separately, avoiding cancellation of the DC term.
                    weights=[expm1(-k*(48-6.2-t)) for t in dates]
                    factor=fsum(c*s for c,s in zip(weights,(1,-1,-1,1)))
                    gap=(first[i]-other[i])*factor/2
                    need(abs((a-b)/2-gap)<2e-13,"kernel and forward solution")
                    gaps.append(gap)
                gap_norm=sqrt(fsum(v*v for v in gaps))
                worst=max(worst,gap_norm)
                min_gap=min(min_gap,gap_norm)
                count+=1
    need(worst<.451*(288*K*K+.03*K)/2,"carry coefficient")
    print("PASS  128 devices, two rate vectors and eight shift corners,",count,"release comparisons")
    print("Largest R slot-work difference",format(biggest,".7g"),"largest terminal coefficient",format(worst,".7g"))
    print("CONTROL  Even the smallest tested exact terminal coefficient is positive",min_gap>0)


def traces(cells):
    profiles=cells.table()
    u,v=profiles[0,1],profiles[1,0]
    rates=(K,K/2,K*.9,K*.7)
    def run(bits):
        deficits=[.3,.2,.6,.75]
        samples=[]
        for j,b in enumerate(bits):
            sk=.01*(-1)**j
            t=(0.,12+sk,24-sk,36+sk,48.)
            for m,flag in enumerate((b,-b,-b,b)):
                for i,parts in enumerate((u if flag==1 else v).parts):
                    k=rates[i]
                    old=left=0.
                    for end in (.75,1.14,1.45,1.7,2.1,2.78,4.,5.,6.2,t[m+1]-t[m]):
                        y=deficits[i]*exp(-k*end)+cells.load(parts,k,end)
                        # Conservation gives the cumulative pump integral.
                        total=deficits[i]+cells.load(parts,0,end)-y
                        samples.append((total-old)/sqrt(end-left))
                        old,left=total,end
                    deficits[i]=y
            for i,y in enumerate(deficits):
                start=0.
                for end in (.01,.05,.1,.25,.5,1.,2.,3.):
                    samples.append(y*(exp(-10*start)-exp(-10*end))/sqrt(end-start))
                    start=end
                deficits[i]*=exp(-30)
                need(round(deficits[i]*2**32)==0,"terminal observation")
        return samples
    signs=list(product((-1,1),repeat=5))
    values=[run(word) for word in signs]
    mean=[fsum(v)/len(signs) for v in zip(*values)]
    H=[[fsum(s[j]*y for y,s in zip(v,signs))/len(signs) for j in range(5)]
       for v in zip(*values)]
    err=max(abs(y-z-fsum(a*b for a,b in zip(row,s)))
            for s,out in zip(signs,values) for row,y,z in zip(H,out,mean))
    norm=sqrt(fsum(a*a for row in H for a in row))
    need(0<norm<.00267 and err<1e-11,"linear record check")
    print("PASS  All 32 five-block sign assignments, 4 distinct rates, release grid invariant")
    print("Finite meter Frobenius norm",format(norm,".6g"),"maximum affine error",format(err,".3g"))
    print("CONTROL  Exact live traces still distinguish orders. No physical noise has been measured.")


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Pass a trusted key-between-two-lessons directory")
    cells,_,_,_=reference(Path(sys.argv[1]))
    weights(cells)
    traces(cells)
