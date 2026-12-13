"""Two complete test calendars for the slow supply model.

The load sequences are deliberately different. They are stresses inside the
hypothesis of budget.py, not a reconstruction of a transistor trajectory.
"""
from pathlib import Path
from math import exp,expm1
from itertools import product
import csv
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

RATE=2_500_000
NA,NR=40*RATE,80*RATE


def calendar(bit):
    # The first 22 slots are public. Follow with the complete link calendar.
    for j in range(22):
        yield 1100, .0025
    for j in range(20_480):
        for v in (bit,1-bit,1-bit,bit):
            yield 1100, (.0022,.0028)[v]
    yield NA-(22+81_920)*1100,.0025


def schmitt(code,y,top):
    while code<top and y>=code+.75:
        code+=1
    while code>0 and y<=code-.75:
        code-=1
    return code


def phase(u,part,bit,rows):
    # y is the sensed port current divided by the gain of the active range.
    acq=part=="active"
    R,q,K=(10000.,1.e-6,13) if acq else (10.,.002,7)
    segments=calendar(bit) if acq else ((NR,.00005),)
    C,r,S=1.,.1,3.3
    code=0 if acq else K
    start=0
    charge=0.
    crossing=[]
    for n,L in segments:
        tau=(R+r)*C
        # Exact solution on a segment with constant load.
        i0=(S-u+r*L)/(R+r)
        def y(k):
            return (i0+(i0-L)*expm1(-(k+.5)/(RATE*tau)))/q
        first,last=y(0),y(n-1)
        assert (first<last)==acq
        target=schmitt(code,last,K)
        assert (target>=code if acq else target<=code)
        assert (schmitt(code,first,K)>=code if acq else schmitt(code,first,K)<=code)
        # Within each segment all samples run in the same direction. Locate
        # every threshold by binary search without storing a 300M-word vector.
        while code!=target:
            edge=code+.75 if acq else code-.75
            lo,hi=-1,n-1
            def reached(p):
                return y(p)>=edge if acq else y(p)<=edge
            while hi-lo>1:
                mid=(lo+hi)//2
                if reached(mid):
                    hi=mid
                else:
                    lo=mid
            assert reached(hi) and (hi==0 or not reached(hi-1))
            code+=1 if acq else -1
            crossing.append(start+hi)
            rows.append((bit,part,start+hi,code))
        dt=n/RATE
        change=(i0-L)*(-expm1(-dt/tau))*tau/C
        u+=change
        charge+=change*C+dt*L
        start+=n
    assert start==(NA if acq else NR)
    print(bit,part,"samples",start,"thresholds",len(crossing),
          "end (V)",f"{u:.10f}","source charge (mC)",f"{charge*1000:.7f}")
    return u,crossing


def compare(a,b):
    # Compare compressed traces at the union of their transition times.
    t=sorted(set(a+b))
    total=0
    for v,w in zip(t,t[1:]+[NA]):
        if sum(x<=v for x in a)!=sum(x<=v for x in b):
            total+=w-v
    return total


def guard_test():
    # An irreversible public record can be implemented with local state.
    # This tests the finite rule, not a physical register.
    count=0
    inputs=(-2,.24,.25,.5,.75,1,1.25,1.75,4)
    for words in product(inputs,repeat=5):
        a,b=0,2
        for y in words:
            new_a=max(a,schmitt(a,y,2))
            new_b=min(b,schmitt(b,y,2))
            assert 0<=a<=new_a<=2 and 0<=new_b<=b<=2
            a,b=new_a,new_b
        count+=1
    print("PASS  Direction-limited release for",count,"short adversarial input words")


def main(dst):
    rows=[]
    traces=[]
    for bit in (0,1):
        m,a=phase(3.29524995,"active",bit,rows)
        t,b=phase(m,"recharge",bit,rows)
        assert 3.295<=t<=3.305 and len(a)<=13 and len(b)<=7
        traces.append(a)
    print("Active code differences on the two synthetic histories",compare(*traces),"of",NA)
    guard_test()
    with Path(dst).open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(["history","phase","first_new_sample","code"])
        w.writerows(rows)


if __name__=="__main__":
    main(sys.argv[1])
