"""Exact second moments for source laws with bounded changes under exchanges."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def K(r):
    return (r+1)**2/(4*r)


def certify():
    n=6400
    private, public=Q(130,100), Q(103,100)
    for r in (2638,3200):
        assert K(private)**r * 2**6184 < comb(n,r)
    # <= 2^65 words lost before renormalization.
    assert Q(2**65,2**6184)<Q(1,16) and (1-Q(1,4))**2>Q(1,2)
    assert 14*(10239//2)==71666
    # Compare as integers, avoiding repeated reductions of the same powers.
    b=K(public)
    assert b.numerator**71666 < (b.denominator**71666 << 23)
    delta=Q(1,2**160)+Q(1,2**6478)
    assert 15**2 * 2**23 * delta < Q(1,2**128)
    p=1-Q(1,2**64)
    assert 15**2 * Q(2**(4864+352+640+23+2*148),2**6183)<p**2
    assert 15**2 * 44 * Q(2**(23+2*53),2**144)<p**2
    print("PASS  Private swap ratio <= 1.30 and fixed weight give > 6183 bits after short-period test")
    print("PASS  Centre swap ratio <= 1.03 gives relative second moment < 2^23 over fourteen links")
    print("PASS  After capacity and private checks, public rank screen failure < 2^-64")
    print("PASS  640 extra bits per link and 352 helper bits, conditional distance < 2^-148")
    print("PASS  Separate wrong-candidate bound < 2^-53 under the stated independence")


def finite():
    # A two-element private subset and a two-element public subset.
    # Joint likelihood changes by 1.02 per unit change in intersection size.
    subsets=list(map(frozenset,combinations(range(5),2)))
    q=Q(51,50)
    weight={(x,v):q**len(x&v) for x,v in product(subsets,repeat=2)}
    z=sum(weight.values())
    joint={key:p/z for key,p in weight.items()}
    for x,v in joint:
        for t in subsets:
            if len(x^t)==2:
                assert 1/q<=joint[x,v]/joint[t,v]<=q
            if len(v^t)==2:
                assert 1/q<=joint[x,v]/joint[x,t]<=q
    a,b=subsets[0],subsets[-1]
    assert joint[a,a]*joint[b,b]!=joint[a,b]*joint[b,a]
    for v in subsets:
        column=[joint[x,v] for x in subsets]
        assert len(column)*sum(t*t for t in column)/sum(column)**2 <= K(q)**2
    # Tilt public configurations as well, keeping both exchange bounds.
    tilt=Q(1005,1000)
    law={(x,v):p*tilt**int(0 in v) for (x,v),p in joint.items()}
    assert q*tilt<Q(103,100)
    weights=[sum(law[x,v] for x in subsets) for v in subsets]
    assert len(set(weights))>1
    assert len(weights)*sum(t*t for t in weights)/sum(weights)**2 <= K(q*tilt)**2
    print("PASS  Exhaustive 100-state law with actual private/public dependence and a biased rank")


if __name__=="__main__":
    certify()
    finite()
