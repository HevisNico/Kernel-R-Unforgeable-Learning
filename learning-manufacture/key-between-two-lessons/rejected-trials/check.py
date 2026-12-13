"""Finite checks for the modified acquisition law and 6400-bit correction."""
from collections import Counter
from itertools import product
from random import Random
from link import *


def expect_abort(f,why):
    try:
        f()
    except Abort as e:
        assert str(e)==why,(e,why)
        return
    raise AssertionError(why)


def basic():
    assert not any(evaluations(G)) and G.bit_length()==DEG+1
    # Check that the challenge field is a field using the factors 2 and 3 of 144.
    x=2
    for j in range(1,145):
        x=gf_mul(x,x)
        if j in (48,72):
            a,b=F144,x^2
            while b:
                a,b=b,rem(a,b)
            assert a==1
    assert x==2
    print("PASS  BCH degree 208 and 32 roots. Binary field degrees 13 and 144 checked.")
    # All public patterns on six blocks for a correlated four-symbol source.
    # Group by accepted positions, accepted weight, unequal-rejection flags,
    # repeated values of equal pairs and residual unpaired rejections.
    types=(7,5,2,3)
    freq=Counter()
    for seq in product(range(4),repeat=6):
        w=1
        for z in seq:
            w*=types[z]
        keep=tuple(i for i,t in enumerate(seq) if t in (1,2))
        bits=tuple(int(seq[i]==2) for i in keep)
        rej=[z//3 for z in seq if z in (0,3)]
        pairs=list(zip(rej[::2],rej[1::2]))
        flags=tuple(a+b for a,b in pairs)
        seed=tuple(a for a,b in pairs if a!=b)
        view=(keep,sum(bits),flags,tuple(rej[len(pairs)*2:]))
        freq[view,bits,seed]+=w
    from math import comb
    grouped={}
    for (view,bits,seed),mass in freq.items():
        cnt,first=grouped.get(view,(0,mass))
        assert first==mass
        grouped[view]=(cnt+1,first)
    for (keep,w,flags,_),(n,_) in grouped.items():
        assert n==comb(len(keep),w)*2**flags.count(1)
    print("PASS  All 4096 six-block histories of an asymmetric source, conditional counts and public coin orders")
    for n,m in ((4,3),(6,2)):
        for v in range(1,1<<n):
            counts=Counter(toeplitz(v,s,n,m) for s in range(1<<(n+m-1)))
            assert len(counts)==1<<m and len(set(counts.values()))==1
            hits=sum(systematic(v,s,n,m)==0 for s in range(1<<(n-1)))
            assert hits==(1<<(n-1-m) if v>>m else 0)
    print("PASS  Every nonzero difference and seed for two small Toeplitz and systematic maps")
    forced={e:((1<<N)-1,sum(1<<j for j in range(N+1,BLOCKS,2))) for e in LINKS}
    expect_abort(lambda:public_coins(forced),"short period")
    x=sum(1<<j for j in range(0,N,2))
    expect_abort(lambda:help_word(x,17),"short period")
    for d in range(1,65):
        v=sum(1<<i for i in range(0,N,d))
        expect_abort(lambda:screen(v,N),"short period")
    print("PASS  All periods 1 to 64 rejected, including a balanced alternation and a stuck public seed")
    # These inputs are determined entirely by a public integer. No physical
    # unpredictability can be inferred from the superficial tests.
    fixed=Random(2026)
    x=fixed.getrandbits(N)
    z=fixed.getrandbits(PUBLIC)
    screen(z,PUBLIC)
    assert reconcile(x,0,help_word(x,z&TAG),z&TAG)==x
    print("CONTROL  A public deterministic generator still passes both screens")
    expect_abort(lambda:help_word(0,42),"weight outside entropy budget")
    expect_abort(lambda:public_coins({e:(FULL,0) for e in LINKS}),"too few public coins")
    expect_abort(lambda:public_coins({e:(0,0) for e in LINKS}),"too few private contacts")
    print("PASS  Abort on short private data, short public data and insufficient weight class")


def errors():
    r=Random(6013)
    cases=0
    for f in range(17):
        for s in range(33-2*f):
            ix=r.sample(range(N),s+f)
            mis=sum(1<<i for i in ix[:s])
            err=sum(1<<i for i in ix[s:])
            x=r.getrandbits(N)
            a=r.getrandbits(144)
            assert reconcile((x^err)&(WORD^mis),mis,help_word(x,a),a)==x
            cases+=1
    assert cases==289
    print("PASS  All 289 allowed (erasure count, error count) pairs, one random placement per pair")
    expect_abort(lambda:correct(0,(1<<33)-1,0),"too many erasures")
    # Same weight and same residue for different inputs: use an even-weight
    # nonzero multiple of the generator. Check the extra confirmation step.
    d=G^(G<<1)
    ones=list(positions(d))
    x=sum(1<<i for i in ones[::2])|(((1<<3000)-1)<<300)
    y=x^d
    assert x!=y and x.bit_count()==y.bit_count() and rem(x)==rem(y)
    assert correct(y,0,rem(x))==y
    expect_abort(lambda:reconcile(y,0,help_word(x,7),7),"confirmation failed")
    print("CONTROL  Equal-weight alternative with the same BCH residue, rejected by the independent fingerprint")
    print("PASS  Abort on 33 erasures")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    basic()
    errors()
