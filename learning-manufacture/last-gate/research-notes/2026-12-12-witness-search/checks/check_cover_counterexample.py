"""Finite tests for the Section 7 counterexample. Python 3.12, standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def group_ratios():
    G = [p for p in permutations(range(5))
         if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2==0]
    index = {x:i for i,x in enumerate(G)}
    mul = [[index[tuple(a[i] for i in b)] for b in G] for a in G]
    inv = [r.index(0) for r in mul]
    def ratio(a,b):
        return mul[a][inv[b]]
    assert len(G)==60 and G[0]==tuple(range(5))
    assert [h for h in range(60) if all(mul[h][x]==mul[x][h] for x in range(60))]==[0]
    checked = 0
    for a,b,h in product(range(60),repeat=3):
        base = ratio(a,b)
        assert mul[inv[a]][mul[a][h]]==h
        assert ratio(mul[a][h],mul[b][h])==base
        # The common leader and its inverse have already been cancelled.
        second = ratio(mul[h][mul[a][h]],mul[h][mul[b][h]])
        assert second==mul[mul[h][base]][inv[h]]
        assert (second==base)==(mul[h][base]==mul[base][h])
        checked += 1
    assert checked==216000
    print("A5 multiplier triples",checked)


def binary_code():
    # A concrete seven-output code. The low bit is the tag.
    cols = [1,2,4,8,16,32,64,97,109,88,22,11,114,85]
    masks = [sum(1<<j for j,c in enumerate(cols) if (a&c).bit_count()%2)
             for a in range(128)]
    weights = [v.bit_count() for v in masks]
    assert len(set(masks))==128 and min(weights[1:])>=4
    D = 1<<19
    counts = [0]*128
    direct = 0
    for x in range(1<<len(cols)):
        val = 0
        for j,c in enumerate(cols):
            if (x>>j)&1:
                val ^= c
        tag = (x&masks[1]).bit_count()%2
        guess = sum(((x&masks[2<<j]).bit_count()%2)<<j for j in range(6))
        assert val==(tag|(guess<<1))
        counts[val] += (D-1)**(len(cols)-x.bit_count())
        direct += 1
    total = D**len(cols)
    assert sum(counts)==total
    for a,w in enumerate(weights):
        fourier = sum((-1)**((a&u).bit_count()%2)*m for u,m in enumerate(counts))
        assert fourier==(D-2)**w * D**(len(cols)-w)
    chars = [[1-2*((a&u).bit_count()%2) for u in range(128)] for a in range(128)]
    for x,y in product(range(128),repeat=2):
        test = (x&1)==(y&1) and (x>>1)==(y>>1)
        assert sum(c[x]*c[y] for c in chars)==128*test
    print("Nonzero code frequencies",len(weights)-1,"weights",min(weights[1:]),max(weights))
    print("Code inputs",direct,"tag and guess equality pairs",128**2)


def coordinates(d):
    return [sum(1<<x for x in range(1<<d) if (x>>i)&1) for i in range(d)]


def monomials(V):
    return V+[a&b for a,b in combinations(V,2)]


def reduce_binary(x,piv):
    y = 0
    while x and x.bit_length() in piv:
        v,w = piv[x.bit_length()]
        x ^= v
        y ^= w
    return x,y


def restrictions(V,N):
    piv = {}
    bad = 0
    for f in V:
        x,y = reduce_binary(f&N,piv)
        if x:
            piv[x.bit_length()] = x,f^y
        else:
            bad |= f^y
    return piv,bad


def span(V):
    out = [0]
    for v in V:
        out += [x^v for x in out]
    return out


def cubic_comparison():
    x = coordinates(6)
    g = (x[0]&x[1]&x[2])^(x[3]&x[4]&x[5])
    assert g.bit_count()==14
    atoms = monomials(x)
    assert len(atoms)==21
    left,right = span(atoms[:10]),span(atoms[10:])
    peak = 0
    full = (1<<64)-1
    for a in left:
        for b in right:
            q = a^b
            signed = 64-2*(q^g).bit_count()
            # Under [Y=g(X)], the sign of Y+Q(X) has this numerator.
            # Before conditioning, an independent fair Y gives mean zero.
            assert signed==sum((part.bit_count()-2*(q&part).bit_count())*sign
                               for part,sign in ((full^g,1),(g,-1)))
            peak = max(peak,abs(signed))
    assert Fraction(peak,64)==Fraction(9,16)
    print("Six-bit quadratics up to sign",len(left)*len(right),"peak gap",Fraction(peak,64))


def target(x):
    return x[6]^(x[0]&x[3])^(x[1]&x[4])^(x[2]&x[5])^(x[0]&x[1]&x[2])


def trace():
    x = coordinates(10)
    full = (1<<1024)-1
    P = target(x)
    N = full^P
    for complement in (0,1):
        V = [full]+x
        w = (x[7]&x[8]&x[9])^(full if complement else 0)
        gates = [(x[7],x[8]),(x[7]&x[8],x[9])]+[(w,x[i]) for i in range(3)]
        gates.append((w&x[0],x[1]))
        live = P
        losses = []
        dims = []
        assert len(restrictions(V,N)[0])==len(V)
        assert restrictions(monomials(V),N)[1]==0
        for a,b in gates:
            basis,_ = restrictions(V,full)
            assert reduce_binary(a,basis)[0]==reduce_binary(b,basis)[0]==0
            rank = len(restrictions(V,N)[0])
            V.append(a&b)
            dim = len(restrictions(V,N)[0])
            assert dim==rank+1
            dims.append(dim)
            _,bad = restrictions(monomials(V),N)
            after = P&~bad
            assert not after&~live
            losses.append(live^after)
            live = after
        assert losses==[0]*5+[w&P]
        assert live==P&~w
        assert (w&P).bit_count()==[64,448][complement]
        assert reduce_binary(w&P,restrictions(monomials(V),full)[0])[0]==0
        print("Complement",complement,"negative ranks",dims,"loss sizes",
              [q.bit_count() for q in losses])


def cover():
    x = coordinates(7)
    full = (1<<128)-1
    P = target(x)
    N = full^P
    Q = [full]+monomials(x)
    assert P.bit_count()==N.bit_count()==64
    ranks = [len(restrictions(Q,c)[0]) for c in (P,N)]
    assert ranks==[29,29]
    phases = []
    cube_basis = restrictions(Q,full)[0]
    for a in range(8):
        point = sum(1<<z for z in range(128) if z%8==a)
        f = P^point
        assert reduce_binary(f,cube_basis)[0]==0
        phases.append(f)
    for z in range(128):
        signs = sum(1-2*((q>>z)&1) for q in phases)
        assert 6-signs==12*((P>>z)&1)
    # Exhaust all affine multipliers of x6. On each slice certify the
    # distance bounds by the degree of the resulting restricted polynomial.
    y = coordinates(6)
    U = (1<<64)-1
    g = target(y+[0])
    QQ = [U]+monomials(y)
    assert reduce_binary(g,restrictions(QQ,U)[0])[0]!=0
    count = 0
    for ell in span([U]+y):
        if ell in (0,U):
            continue
        assert ell.bit_count()==32
        # If both slices are constant, q0 and q0+g are constant there.
        # Absorb these two constants into q0 by adding an affine function.
        assert reduce_binary(g&ell,restrictions(QQ,U)[0])[0]!=0
        count += 1
    assert count==126
    assert max(6,8*Fraction(3,4),3+4*Fraction(3,4),6*Fraction(1,4)+4)==6
    cost = Fraction(1,2)+8*Fraction(1,12)
    assert cost==Fraction(7,6)
    print("Seven-bit class ranks",ranks,"nonconstant slices",count,"exact cost",cost)


def stopping_sets():
    # Test union closure and the good-coordinate deduction on all 3-uniform
    # hypergraphs on five vertices, using cutoff 2 and forbidden sizes 2,3.
    rows = [sum(1<<v for v in e) for e in combinations(range(5),3)]
    passed = 0
    for m in range(1<<len(rows)):
        edges = [r for i,r in enumerate(rows) if (m>>i)&1]
        stop = {d for d in range(32) if all((e&d).bit_count()!=1 for e in edges)}
        assert all((a|b) in stop for a in stop for b in stop)
        if all(d.bit_count() not in (2,3) for d in stop):
            union = 0
            for d in stop:
                if d.bit_count()<2:
                    union |= d
            assert union in stop and union.bit_count()<2
            passed += 1
    assert passed>0
    print("Hypergraphs",1<<len(rows),"satisfying the interval condition",passed)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    group_ratios()
    binary_code()
    cubic_comparison()
    trace()
    cover()
    stopping_sets()
