"""Exact finite checks for the integer extension and the forest argument."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random


def mul(a,b):
    return tuple(a[j] for j in b)


def inv(a):
    return tuple(a.index(j) for j in range(len(a)))


def ordered(seq):
    out=E
    for a in seq:
        out=mul(out,a)
    return out


E=tuple(range(5))
G=[x for x in permutations(E) if sum(a>b for a,b in combinations(x,2))%2==0]
triples=list(combinations(range(7),3))
sets=[q for i in range(4) for q in combinations(range(7),i)]
powers={a:[E,a,mul(a,a)] for a in G}


def slice_weights(r):
    for vals in product(range(r),repeat=6):
        t=vals+((1-sum(vals))%r,)
        w=sum(prod(r*(t[j]==0)-1 for j in q) for q in sets)
        yield t,w


def move(xs,idx,h,t):
    ys=list(xs)
    suffix=E
    for i in reversed(range(9)):
        if i in idx:
            factor=powers[h][t[idx.index(i)]]
            ys[i]=ordered([xs[i],suffix,factor,inv(suffix)])
        suffix=mul(xs[i],suffix)
    return tuple(ys)


def group_checks():
    assert len(G)==60
    assert -168281*2**12+1297*3**12==1
    rng=Random(1701)
    for r in (2,3):
        roots=[g for g in G if ordered([g]*r)==E]
        codes={mul(a,b):(a,b) for a,b in product(roots,repeat=2)}
        assert set(codes)==set(G)
        w=list(slice_weights(r))
        assert len(w)==r**6 and sum(b for _,b in w)==r**6
        for tri in triples:
            marginal=Counter()
            for t,weight in w:
                marginal[tuple(t[i] for i in tri)] += weight
            assert set(marginal)==set(product(range(r),repeat=3))
            assert all(v==r**6*(s==(0,0,0)) for s,v in marginal.items())
        # Every first-step slice point and a varied second-step point.
        # The second step's full marginal follows from the same slice identity.
        xs=tuple(rng.choices(G,k=9))
        p=ordered(xs)
        idx=(0,1,3,4,5,7,8)
        for y in G:
            a,b=codes[mul(inv(p),y)]
            for j,(t,weight) in enumerate(w):
                first=move(xs,idx,a,t)
                assert ordered(first)==mul(p,a)
                second=move(first,idx,b,w[(j+1)%len(w)][0])
                assert ordered(second)==y
                assert all(xs[i]==first[i]==second[i] for i in (2,6))
        print(f'r={r}: {len(roots)} roots, 60 corrections, {len(w)} slice points, '
              f'{len(triples)*r**3} integer marginal entries, {len(G)*len(w)} two-step words.')
    print('Bézout identity: -168281 * 4096 + 1297 * 531441 = 1.')


def active(parent,marked):
    # Row i creates blocks 8*i+1 to 8*i+8. Several rows may share a parent.
    hit=set(marked)
    used=set()
    for i in reversed(range(len(parent))):
        if sum(8*i+j in hit for j in range(1,9))>=4:
            hit.add(parent[i])
            used.add(i)
    return used


def check_cost():
    rng=Random(601)
    examples=0
    tight=0
    for size in range(1,31):
        for rep in range(500):
            parent=[rng.randrange(8*i+1) for i in range(size)]
            blocks=range(8*size+1)
            raw=set(rng.sample(blocks,rng.randrange(len(blocks)+1)))
            fewer={v for v in raw if rng.randrange(3)}
            a=active(parent,raw)
            assert active(parent,fewer)<=a
            if a:
                assert len(raw-{0}) >= 3*len(a)+1
                tight += len(raw-{0}) == 3*len(a)+1
            examples+=1
        # A chain in which every active row but one consumes a mark from below.
        parent=[0]+[8*(i-1)+1 for i in range(1,size)]
        touched={8*i+j for i in range(size) for j in (2,3,4)}
        touched.add(8*(size-1)+1)
        assert len(touched)==3*size+1 and len(active(parent,touched))==size
    print(f'{examples} touched-set comparisons, {tight} random tight examples, '
          '30 sharp chains with 3a+1 initial marks.')


def check_params():
    # sigma, alpha, pi, gamma, w0, xi, beta. Thousandths are exact.
    for profile in [(730,270,460,490,470,491,753),
                    (730,270,271,273,272,275,860),
                    (730,170,180,185,185,190,900),
                    (990,10,12,14,13,16,990)]:
        sigma,alpha,pi,gamma,w,xi,beta=[F(x,1000) for x in profile]
        assert alpha+sigma<=1 and alpha<pi<gamma<xi<min(F(495,1000),2-2*beta)
        assert pi<w<xi and 0<=beta-sigma<pi
        L=4
        while 1-L*(1-beta)>=w:
            L+=1
        c=F(999,1000)
        def exponent(x,j):
            return ((beta-xi)*x+(2-xi)*j-(1-beta)*c
                    -3*(1-xi)*max(c,j+max(0,x-1)))
        bound=beta-xi-(2-beta-2*xi)*c
        # Include every vertex of the piecewise linear regions plus a grid.
        xs=[F(i,10) for i in range(21)]+[1+c]
        points=[(x,j) for x in xs for j in (0,c,max(0,c-max(0,x-1)),3600)]
        assert max(exponent(x,j) for x,j in points)==exponent(1,c)==bound<0
        print(f'beta={float(beta):.3f}, alpha={float(alpha):.3f}, '
              f'gamma={float(gamma):.3f}, L={L}, max exponent={float(bound):.6f}.')


def powers_check():
    # The integer polynomial for XOR truncated to the first ell layers.
    for n in range(1,13):
        for ones in range(n+1):
            from math import comb
            for ell in range(1,9):
                approx=sum((-2)**(i-1)*comb(ones,i) for i in range(1,ell+1))
                assert (approx-(ones%2))%(2**ell)==0
    print('XOR truncation checked through 12 terms and modulus 256.')


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    group_checks()
    check_cost()
    check_params()
    powers_check()
