"""Finite swap checks. Run with assertions enabled."""
from itertools import permutations, product, combinations
from math import cos, sin, exp, sqrt, prod, log, pi
from cmath import exp as cexp
from random import Random
assert __debug__
rng = Random(20261212)
elts = [p for p in permutations(range(5)) if not
        sum(p[i]>p[j] for i,j in combinations(range(5),2)) % 2]
assert len(elts)==60
def mul(u,v):
    return tuple(u[i] for i in v)
def inv(u):
    return tuple(u.index(i) for i in range(5))
A,B=(1,2,0,3,4),(1,0,3,2,4)
P,Q=mul(A,B),mul(B,A)
g=mul(inv(P),Q)
assert g==(3,2,1,0,4)
assert mul(g,g)==elts[0] and mul(P,g)==Q and mul(Q,g)==P
def hash_table():
    return dict(zip(elts,rng.sample([1]*30+[-1]*30,60)))
def sign(x):
    return 1-2*(x.bit_count()%2)
def control():
    h=hash_table()
    def diff(x):
        return (h[mul(P,x)]-h[mul(Q,x)])//2
    assert sum(map(diff,elts))==0
    count=0
    for tail in elts:
        d0,d1=diff(tail),diff(mul(g,tail))
        assert d0 == -d1
        for parity in (0,1):
            values=(d0,d1) if parity==0 else (d1,d0)
            for active in range(256):
                got=sum(sign(w)*values[(active&w).bit_count()%2] for w in range(256))
                assert got==256*values[0]*(active==255)
                count+=1
    print("Eight-position differences",count)
def characteristic():
    worst=0
    for _ in range(80):
        pairs=[]
        for _ in range(9):
            h=hash_table()
            tails=rng.choices(elts,k=4)
            x=[h[mul(P,u)] for u in tails]
            y=[h[mul(Q,u)] for u in tails]
            pairs.append((x,y))
        angles=[rng.uniform(-1,1) for _ in range(4)]
        def dot(x):
            return sum(a*b for a,b in zip(x,angles))
        lhs=abs(sum(cexp(1j*sum(dot(p[t]) for p,t in zip(pairs,bits)))
                    for bits in product(range(2),repeat=9))/512)
        rhs=prod(abs(cos((dot(x)-dot(y))/2)) for x,y in pairs)
        worst=max(worst,abs(lhs-rhs))
        assert abs(lhs-rhs)<1e-12
    print("Sign configurations",80*512,"maximum error",worst)
def residues():
    # Two distinct labels with a shared uniform balanced table.
    bits=[0]*30+[1]*30
    pairs=[(bits[i],bits[j]) for i in range(60) for j in range(60) if i!=j]
    assert len(pairs)==3540
    assert sum(a!=b for a,b in pairs)==1800
    # All nonzero frequencies for small moduli.
    counts=[pairs.count((i,j))/3540 for i,j in product(range(2),repeat=2)]
    trials=0
    for W in range(2,65):
        for a,b in product(range(W),repeat=2):
            if a==b==0:
                continue
            phi=sum(p*cexp(2j*pi*(a*i+b*j)/W)
                    for p,(i,j) in zip(counts,product(range(2),repeat=2)))
            assert abs(phi) <= exp(-1/(W*W))+1e-12
            trials+=1
    print("Nonzero frequencies",trials)
def constants():
    # Chebyshev bound on the chance of a typical tail.
    for k in range(297,10001):
        ell=k-10
        assert ell/4/(.72*ell-k/3)**2 < .01
    assert 4/(pi*10**6*.005)<.001
    assert 2*1.005/.999<2.02
    assert .03*(30/59-4*.1**2/3)>1/80
    margin=.72*log(60)-log(1.02*1.07*sqrt(80*exp(1)))-.1*log(2)-.01
    assert margin>.08
    print("Logarithmic margin",margin)
if __name__=="__main__":
    control()
    characteristic()
    residues()
    constants()
