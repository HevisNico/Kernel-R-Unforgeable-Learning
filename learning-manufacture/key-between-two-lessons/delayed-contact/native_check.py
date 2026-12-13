"""Numerical cross-check of the two pulse orders on the pinned 90-digit model."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from functools import lru_cache
import sys


def main(base):
    for name,sig in (
        ("native.py","2f294d97f5ee71738fcf4064be05d25ecb6e08048a6336481e458e6357a0b3b9"),
        ("guards.py","b022908b306b782929b59a1f5db036a10874307b066ea5dcf9287373931847e5")):
        if sha256((base/name).read_bytes()).hexdigest()!=sig:
            raise ValueError("Reference mismatch "+name)
    sys.path.insert(0,str(base.resolve()))
    import native as n
    mp,r = n.mp,n.n
    fmt=lambda x:mp.nstr(x,10)
    window = (r("2.75"),r("2.775"),r("2.80"))
    bds = tuple(map(r,("4.8","4.8","7","14")))

    @lru_cache(None)
    def tx(index,bit):
        p = n.gate(index)[0]
        t = r(("0.75","1.14")[bit])
        f = n.root(lambda x:p.gain*n.h(x)-n.LIMIT,r(".4515"))
        return t+f,n.offset([*p.parts,n.drive(p,0,f),*n.protected(f)],t)

    def simulate(idx,bit):
        a,b,i,j,h,x,y=idx
        p=n.outer(i,i,-i,i,i)
        q=n.outer(j,j,-j,j,j)
        fA,A=tx(a,bit)
        fB,B=tx(b,1-bit)
        ta,tb=fA+r(".01"),fB+r(".03")
        F,R=n.receiver(p,q,ta-1,tb-1)
        out,G=n.public_stage(n.gate(h,x,y),F)
        assert max(ta,tb)+1<window[0]
        currents=[]
        for t in window:
            v=[]
            for port,arrival in ((p,ta),(q,tb)):
                s,e,H,l=port.parts[-1]
                x0=t-arrival
                v.append(H*mp.exp(-l*(x0-s)) if s<=x0<e else r(0))
            assert all(int(v[0]+d>r(".115"))==bit for d in (r("-.11"),r(".11")))
            assert all(int(v[1]+d>r(".115"))==1-bit for d in (r("-.11"),r(".11")))
            currents.append(v[bit^1])
        W=[A,B,n.offset(R,1),n.offset(G,1)]
        assert all(0<=s<e<r("6.2") for row in W for s,e,_,_ in row)
        return tuple(v+1 for v in out), W,min(currents)

    @lru_cache(None)
    def weighted(pieces,k):
        # Integrate each exponential work segment to slot time 7.
        tot=0
        for a,b,H,l in pieces:
            z=k-l
            dt=b-a
            tot+=H*mp.exp(-k*(7-a))*(mp.expm1(z*dt)/z if z else dt)
        return tot

    def advance(pair,times,k,finish):
        d=r(".5")
        cur=r(0)
        for t,w in zip(times,pair,strict=True):
            assert t>=cur
            d=d*mp.exp(-k*(t-cur+7))+w
            cur=t+7
            assert 0<d<57
        return d*mp.exp(-k*(finish-cur))

    def gap(a,b,times,k,finish=48):
        values=(a,b,b,a) if len(times)==4 else (a,b)
        return abs(advance(values,times,k,finish)-advance([b,a,a,b][:len(times)],times,k,finish))

    cases=0
    worst=r(0)
    ex=[]
    currents=[]
    for idx in product((-1,1),repeat=7):
        a,u,m=simulate(idx,0)
        b,v,h=simulate(idx,1)
        assert a==b
        currents.extend([m,h])
        for W in (u,v):
            for parts,bound in zip(W,bds):
                assert weighted(tuple(parts),r(0))<bound
        for k in map(r,("1e-8","1e-7","4e-7","1e-3")):
            last=mp.log(mp.exp(12*k)+mp.exp(24*k)-1)/k
            assert 35<last<36
            times=(0,12,24,last)
            for cell in range(4):
                x,y=[weighted(tuple(W[cell]),k) for W in (u,v)]
                diff=gap(x,y,times,k)
                assert diff<r("1e-75")
                worst=max(worst,diff)
                cases+=1
                if cell==0:
                    old=gap(x,y,(0,12),k,24)
                    regular=gap(x,y,(0,12,24,36),k)
                    shifted=gap(x,y,(0,12,24,last+r("1e-6")),k)
                    assert old>regular>r("1e-70") and shifted>r("1e-70")
                    if k==r("1e-7"):
                        ex.append((old,regular,shifted,36-last))
                        # The live pump already separates before a late command.
                        before=r(".95")
                        assert before>u[0][0].start and all(w.start>before for w in v[0])
    print("PASS  128 devices, 256 mixed-slot profiles, two labelled drains at three times")
    print("Minimum active drain on this grid",fmt(min(currents)))
    print("PASS  Exact schedule, checked device-rate-cell cases",cases)
    print("Maximum numerical endpoint gap",fmt(worst))
    print("CONTROL  Original, equal spacing, and 1e-6 clock perturbation all distinguish at exact precision")
    print("First transmitter example, k=1e-7. Absolute terminal gaps then required clock advance")
    print(*(fmt(t) for t in ex[0]))
    print("CONTROL  The early transmitter was active before the late command")
    print("The identity follows from the exponential weights. Numerical agreement is a check.")


if __name__=="__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Pass the trusted private-sum directory and keep assertions enabled")
    main(Path(sys.argv[1]))
