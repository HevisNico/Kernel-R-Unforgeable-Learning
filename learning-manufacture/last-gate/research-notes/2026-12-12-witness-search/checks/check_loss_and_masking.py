"""Finite tests for Loss and Masking. Python 3.12, standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def reduce_row(x, piv):
    y = 0
    while x and x.bit_length() in piv:
        v, w = piv[x.bit_length()]
        x ^= v
        y ^= w
    return x, y


def insert(piv, x, y):
    x, add = reduce_row(x, piv)
    y ^= add
    if x:
        piv[x.bit_length()] = x,y
        return 0
    return y


def group():
    G = [p for p in permutations(range(5))
         if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2 == 0]
    idx = {p:i for i,p in enumerate(G)}
    mul = [[idx[tuple(a[i] for i in b)] for b in G] for a in G]
    inv = [v.index(0) for v in mul]
    assert len(G)==60 and G[0]==tuple(range(5))
    def ordered(seq):
        x = 0
        for y in seq:
            x = mul[x][y]
        return x
    # Multiply the current binary basis by each difference g - 1.
    D = [(1<<i)^1 for i in range(1,60)]
    ranks = [len(D)]
    for _ in range(4):
        piv = {}
        for v in D:
            for j in range(1,60):
                x = v
                for b in bits(v):
                    x ^= 1 << mul[b.bit_length()-1][j]
                insert(piv,x,0)
        D = [v for v,_ in piv.values()]
        ranks.append(len(D))
    assert ranks==[59]*5
    rng = Random(44321)
    tests = 0
    for i,j in permutations(range(9),2):
        before = [rng.randrange(60) for _ in range(9)]
        target = ordered(before)
        for val in range(60):
            after = before.copy()
            after[i] = val
            after[j] = ordered([inv[ordered(after[:j])],target,inv[ordered(after[j+1:])]])
            assert ordered(after)==target
            assert Counter(before+[after[i],after[j]])==Counter(after+[before[i],before[j]])
            tests += 1
    assert tests == 4320
    print("A5 binary ranks",ranks,"compensations",tests)


def local_choices():
    cases = Counter()
    # Pin flags, (2,0), (0,2), (2,1), (1,2), (2,2), then (1,1) blocks.
    for p,q,e,f,u,v,w in product(range(2),repeat=7):
        if p+e+u+w>1 or q+f+v+w>1:
            continue
        for both in range(5):
            a = p+q+e+f+both+2*(u+v)+3*w
            if a>4-int(e+f+u+v+w>0):
                continue
            l,r = 9-p-2*e-both-2*u-v-2*w,9-q-2*f-both-u-2*v-2*w
            assert min(l,r)>=5
            for i,j in product(range(l+1),range(r+1)):
                if i+j<=6-a:
                    assert max(0,i-l+5)+max(0,j-r+5)<=4
            cases[a] += 1
    assert sum(cases.values()) == 37
    print("Contracted pair patterns by defect",sorted(cases.items()))
    # In the four-position variant, a is the raw overlap and c lies in S.
    nconf = ntests = 0
    for a,h,k,c in product(range(4),repeat=4):
        if c>min(a,h,k) or max(h,k)+a-c>5:
            continue
        l,r = 9-a-h+c,9-a-k+c
        assert min(l,r)>=max(4,6-a)
        nconf += 1
        for i,j in product(range(4),repeat=2):
            if i+j<=5-a:
                assert max(0,i-l+4)+max(0,j-r+4)<=3
                if i+j>=4:
                    assert a+2*(i+j)>7
                ntests += 1
    print("Four-position pair configurations",nconf,"third-row hit splits",ntests)


def solve(A,b):
    M = [[F(x) for x in row+[v]] for row,v in zip(A,b)]
    for k in range(len(M)):
        j = next(j for j in range(k,len(M)) if M[j][k])
        M[k],M[j] = M[j],M[k]
        M[k] = [x/M[k][k] for x in M[k]]
        for j in range(len(M)):
            if j!=k:
                M[j] = [x-M[j][k]*y for x,y in zip(M[j],M[k])]
    return [row[-1] for row in M]


def gram():
    # Four public parities on triples of the 15 positions outside a binary pin.
    rows = [7<<(3*j) for j in range(4)]
    chars = [a for a in range(16) if a.bit_count()<=2]
    def sign(a,y):
        return 1-2*((a&y).bit_count()%2)
    for pin in (0,1):
        dist = Counter(sum((((z&r).bit_count() & 1)<<i) for i,r in enumerate(rows))
                       for z in range(1<<15) if z.bit_count()+pin==8)
        size = sum(dist.values())
        assert size==6435 and len(chars)==11 and len(dist)==16
        mom = [sum(n*sign(a,y) for y,n in dist.items()) for a in range(16)]
        assert any(mom[a] for a in chars if a)
        coeff = solve([[mom[a^b] for b in chars] for a in chars],[size]+[0]*10)
        W = {y:sum(c*sign(a,y) for a,c in zip(chars,coeff)) for y in dist}
        assert 0<min(W.values())<1<max(W.values())
        chk = [sum(n*W[y]*sign(a,y) for y,n in dist.items()) for a in chars]
        assert chk==[size]+[0]*10
        for i,j in combinations(range(4),2):
            for v,w in product(range(2),repeat=2):
                mass = sum(n*W[y] for y,n in dist.items()
                           if (y>>i)&1==v and (y>>j)&1==w)
                assert mass==F(size,4)
        print("Pin",pin,"words",size,"moments",len(chk),"density",min(W.values()),max(W.values()))


def mask_check():
    # The first two raw bits form the retained family. The other four vary freely.
    full = (1<<64)-1
    base = [full]+[sum(1<<z for z in range(64) if (z>>i)&1) for i in range(6)]
    selector = base[1]&base[2]
    rng = Random(20261212)
    total = Counter()
    def form(V,mask):
        out = 0
        for b in bits(mask):
            out ^= V[b.bit_length()-1]
        return out
    def survivors(V,N):
        piv = {}
        bad = 0
        for u,v in combinations_with_replacement(V,2):
            w = u&v
            bad |= insert(piv,w&N,w)
        return full & ~(N|bad)
    def run(gates,N):
        # Keep a reference trace and a list of replacements after normalization.
        A,B = base.copy(),base.copy()
        live = survivors(A,N)
        assert live==full^N
        piv = {}
        for a in base:
            insert(piv,a&N,a)
        losses = []
        for i,j in gates:
            x = form(A,i)&form(A,j)
            y = form(B,i)&form(B,j)
            assert not (x^y)&(live|N)
            rem,c = reduce_row(y&N,piv)
            if rem:
                insert(piv,y&N,y)
            else:
                assert not (c^y)&(live|N)
                y = c
                total["deletions"] += 1
            A.append(x)
            B.append(y)
            after = survivors(A,N)
            assert after==survivors(B,N) and not after & ~live
            loss = live ^ after
            assert rem or loss==0
            losses.append(loss)
            live = after
        total["gates"] += len(gates)
        return losses,A[-1]
    d = len(base)
    for trial in range(128):
        i,j,k = rng.sample(range(3,d),3)
        P = base[i]&base[j]&base[k]
        N = full^P
        old = []
        for _ in range(rng.randrange(5)):
            old.append(tuple(rng.randrange(1<<(d+len(old))) for _ in range(2)))
        old.extend([(1<<i,1<<j),(1<<(d+len(old)),1<<k)])
        losses,out = run(old,N)
        assert out==P and sum(losses)==P
        for cheap in (False,True):
            covered = 0
            for level in (0,1):
                gates = [(2,4)]
                s = (1<<d)^level
                chosen = selector ^ (full if level else 0)
                def gate(a,b):
                    gates.append((a,b))
                    return 1<<(d+len(gates)-1)
                mapping = [1<<i for i in range(d)] if cheap else (
                    [s]+[gate(s,1<<i) for i in range(1,d)])
                for a,b in old:
                    u,v = form(mapping,a),form(mapping,b)
                    if cheap:
                        u = gate(s,u)
                    mapping.append(gate(u,v))
                if cheap:
                    gate(s,mapping[-1])
                assert len(gates)==(2*len(old)+2 if cheap else d+len(old))
                sub,output = run(gates,N)
                assert output==P&chosen and sub[0]==0
                assert all(not x&~chosen for x in sub)
                assert sum(sub)==P&chosen and not covered&sum(sub)
                covered |= sum(sub)
                total["replays"] += 1
                total["nonempty"] += sum(bool(x) for x in sub)
            assert covered==P
    assert total["deletions"] and total["nonempty"]>=512
    print("Original traces 128",sorted(total.items()))


def combinatorics():
    # Verify the equal-label indicator expansion for every word on three labels.
    count = 0
    for b in range(1,7):
        signed = [(p,(-1)**sum(p[i]>p[j] for i,j in combinations(range(b),2)))
                  for p in permutations(range(b))]
        for word in product(range(3),repeat=b):
            v = sum(s for p,s in signed if all(word[j]==word[p[j]] for j in range(b)))
            assert v==int(len(set(word))==b)
            count += 1
    num = sum(1-2*int(v==(1<<19)-1) for v in range(1<<19))
    assert F(num,1<<19)==1-F(1,1<<18)
    print("Label strings",count,"19-column mean",F(num,1<<19))


def thinning():
    # Up to nine hits, at most three in any selected pair.
    # Enumerate unordered positive block sizes and all retained subsets.
    splits = subsets = 0
    for a,b,c in product(range(10),range(5),range(4)):
        hits = [1]*a+[2]*b+[3]*c
        if not 4<=sum(hits)<=9:
            continue
        splits += 1
        witnesses = Counter()
        owners = [j for j,h in enumerate(hits) for _ in range(h)]
        for Q in combinations(owners,4):
            witnesses[len(set(Q))] += 1
        assert set(witnesses)<={2,3,4}
        for p in (F(1,2),F(1,5)):
            mass = F(0)
            for mask in range(1<<len(hits)):
                subsets += 1
                k = mask.bit_count()
                if sum(h for j,h in enumerate(hits) if (mask>>j)&1)>=4:
                    mass += p**k*(1-p)**(len(hits)-k)
            assert mass<=sum(n*p**k for k,n in witnesses.items())
    print("Paired-block hit profiles",splits,"weighted subset tests",subsets)
    def rank(rows,cols):
        piv = {}
        for r in rows:
            insert(piv,r&cols,0)
        return len(piv)
    tested = 0
    for A in product(range(8),repeat=3):
        if rank(A,7)!=3:
            continue
        tested += 1
        # Both masks have retention probability one half.
        total = 0
        for I in range(8):
            rows = [r for i,r in enumerate(A) if I&(1<<i)]
            for J in range(8):
                total += rank(rows,J)
        assert 4*total>=3*64
    assert tested==168
    print("Invertible binary 3 by 3 matrices",tested,"restriction pairs",tested*64)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    group()
    local_choices()
    combinatorics()
    gram()
    mask_check()
    thinning()
