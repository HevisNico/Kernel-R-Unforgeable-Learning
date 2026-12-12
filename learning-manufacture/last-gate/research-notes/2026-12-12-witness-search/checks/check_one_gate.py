"""Finite controls for How much can one gate eliminate? Python 3.12 and NumPy."""
from collections import Counter
from itertools import permutations, combinations, combinations_with_replacement
from math import comb
from random import Random
import numpy as np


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


def restrictions(V, N):
    piv = {}
    bad = 0
    for v in V:
        bad |= insert(piv, v & N, v)
    return piv,bad


def span(V):
    out = [0]
    for v in V:
        out += [x ^ v for x in out]
    return out


def moments(V):
    return [a & b for a,b in combinations_with_replacement(V,2)]


def lifts(V,N):
    # Direct column span on N, with each lift recorded as a set of words.
    P = V[0] ^ N
    functions = moments(V)
    def column(z):
        return sum(1<<j for j,f in enumerate(functions) if z & f)
    piv = {}
    for z in bits(N):
        insert(piv,column(z),z)
    H, witnesses = 0, {}
    for z in bits(P):
        rem,T = reduce_row(column(z),piv)
        if not rem:
            assert T.bit_count()%2 == 1 and not (T & P)
            assert all(((T|z) & f).bit_count()%2==0 for f in functions)
            H |= z
            witnesses[z] = T
    _,bad = restrictions(functions,N)
    assert H == P & ~bad
    return H,witnesses


def cube(d):
    return [(1<<(1<<d))-1]+[sum(1<<x for x in range(1<<d) if (x>>i)&1)
                             for i in range(d)]


def transition(V,N,a,b,rng):
    w = a & b
    H,T = lifts(V,N)
    new,_ = lifts(V+[w],N)
    assert not (new & ~H)
    L = H ^ new
    neg,_ = restrictions(V,N)
    rem,c0 = reduce_row(w & N,neg)
    if not rem:
        assert not L and (w ^ c0) & (N|H) == 0
        # Simulate three more gates with the dependent wire replaced by c0.
        U, W = V+[w], V+[c0]
        for _ in range(3):
            i,j = rng.randrange(1<<len(U)),rng.randrange(1<<len(U))
            for trace in (U,W):
                def wire(mask):
                    x = 0
                    for k,v in enumerate(trace):
                        if (mask>>k)&1:
                            x ^= v
                    return x
                trace.append(wire(i) & wire(j))
            assert lifts(U,N)[0] == lifts(W,N)[0]
    allV,_ = restrictions(V,V[0])
    Q,_ = restrictions(moments(V),N)
    detectors,seen = [],0
    for c in span([x for x,_ in allV.values()]):
        err, lift = reduce_row((w & c) & N,Q)
        if err:
            continue
        test = (w & c) ^ lift
        assert test & N == 0
        detectors.append(test)
        for z in bits(test & H & ~seen):
            seen |= z
            patterns = Counter((int(bool(j&a)),int(bool(j&b)),int(bool(j&c)))
                               for j in bits(z | T[z]))
            assert len(patterns)==8 and all(m%2==1 for m in patterns.values())
            assert len(restrictions([V[0],a,b,c,w,a&c,b&c],N)[0])==7
    assert seen == L
    for z in bits(H):
        hits = sum(bool(z & test) for test in detectors)
        assert 2*hits == (len(detectors) if z&L else 0)
    return not rem, bool(L),L.bit_count()


def truth_tables():
    rng = Random(12831)
    V = cube(3)
    for z in bits(V[0]):
        assert transition(V,V[0]^z,V[1],V[2],rng) == (False,True,1)
    totals = [0,0,0]
    for t in range(1800):
        d = 3 + t%3
        V = cube(d)
        # Some arbitrary prefix products, then a candidate gate.
        for _ in range(rng.randrange(3)):
            forms = span(V)
            V.append(rng.choice(forms) & rng.choice(forms))
        size = rng.randrange(1,1<<d)
        N = sum(1<<i for i in rng.sample(range(1<<d),size))
        F = span(V)
        result = transition(V,N,rng.choice(F),rng.choice(F),rng)
        totals = [a+b for a,b in zip(totals,result)]
    assert min(totals)>0
    print("Corners 8, transitions 1800, deletions, loss steps, lost points",totals)


def balance():
    counts = [0,0]
    for i,values in enumerate(([1<<j for j in range(11)],range(1,257))):
        for K in values:
            L = K & -K
            for j in range(L):
                assert comb(K+L-1-j,K-j)%2 == int(j==0)
                counts[i] += 1
            assert comb(K,L)%2 and comb(K-1,K-L)%2
    assert counts[0] == 2047
    tests = 0
    for K in (1,2,3,4,6,8):
        L = K & -K
        width = K+L-1
        data = np.fromiter((i.bit_count()==K for i in range(1<<width)),np.uint8)
        # Upper subset transform over GF(2), all monomials at once.
        for j in range(width):
            p = data.reshape(-1,2,1<<j)
            p[:,0] ^= p[:,1]
        for i,v in enumerate(data):
            if i.bit_count()<L:
                assert v==int(i==0)
                tests += 1
    print("Balancing coefficients", counts, "six slices, monomials",tests)


def synthetic():
    for t in range(1,9):
        V = cube(t+2)
        a,b = V[1:3]
        mask = a & b
        P = mask ^ (1<<3)
        N = V[0] ^ P
        assert lifts(V,N)[0] == P and not lifts(V+[mask],N)[0]
        sizes = [(y & P).bit_count() for y in span(V[3:])[1:]]
        assert set(sizes) == {1<<(t-1)}
        assert P.bit_count()==(1<<t)-1
        # The full product of all input bits occurs in the ANF.
        assert P.bit_count()%2 == 1
    print("Synthetic loss families 8")


def triple_check():
    G = [p for p in permutations(range(5))
         if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2 == 0]
    idx = {p:i for i,p in enumerate(G)}
    mul = np.array([[idx[tuple(a[i] for i in b)] for b in G] for a in G])
    assert len(G)==60 and idx[tuple(range(5))]==0
    # Augmentation powers using a basis at each iteration.
    D = [(1<<i)^1 for i in range(1,60)]
    ranks = [len(D)]
    for _ in range(8):
        piv = {}
        for v in D:
            for j in range(1,60):
                x = v
                for b in bits(v):
                    x ^= 1 << int(mul[b.bit_length()-1,j])
                insert(piv,x,0)
        D = [v for v,_ in piv.values()]
        ranks.append(len(D))
    assert ranks==[59]*9
    # Three rows with six repeats. Their private sets have sizes 3, 6, 6.
    rows = [list(range(9)), [0,1,2]+list(range(9,15)),[3,4,5]+list(range(15,21))]
    slots = list(range(6,21))
    aux = list(range(22,37))
    pin = 21
    rows.extend([[22,23,9,10,37,38,39,40,41], [30,17,18,19,42,43,44,45,46],
                 [11,12,16,24,47,48,49,50,51]])
    # Verify the coverage criterion for this target triple.
    for size in (1,2,3):
        for js in combinations(range(len(rows)),size):
            if js == (0,1,2):
                continue
            U = set().union(*(rows[j] for j in js))
            assert any(a not in U and b not in U for a,b in zip(slots,aux))
    n = 1<<len(slots)
    switches = (np.arange(n)[:,None]>>np.arange(len(slots))) & 1
    rng = np.random.default_rng(12832)
    results = []
    for _ in range(16):
        base = rng.permutation(60)
        if base[pin] == 0:
            base[pin],base[0] = base[0],base[pin]
        w = np.tile(base.astype(np.uint8),(n,1))
        w[:,slots] = np.where(switches,base[aux],base[slots])
        w[:,aux] = np.where(switches,base[slots],base[aux])
        assert np.all(w[:,pin]!=0) and np.all(np.sort(w,axis=1)==np.arange(60))
        y = []
        for row in rows:
            v = np.zeros(n,dtype=int)
            for i in row:
                v = mul[v,w[:,i]]
            y.append(v)
        truth = np.zeros(n,dtype=np.uint8)
        selected = None
        for size in (1,2,3):
            for js in combinations(range(len(rows)),size):
                table = rng.integers(2,size=(60,)*size,dtype=np.uint8)
                term = table[tuple(y[j] for j in js)]
                truth ^= term
                if js == (0,1,2):
                    selected = table
                else:
                    assert not int(term.sum())%2
        diff = []
        for j,(start,length) in enumerate([(0,3),(3,6),(9,6)]):
            corners = np.arange(1<<length)<<start
            diff.append(np.flatnonzero(np.bincount(y[j][corners],minlength=60)%2))
        right = int(selected[np.ix_(*diff)].sum())%2
        assert int(truth.sum())%2 == right
        results.append(right)
    assert set(results)=={0,1}
    print("Ranks of augmentation powers", ranks)
    print("Balanced triple cubes 16, corners", n*16, "nonzero sums",sum(results))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    truth_tables()
    balance()
    synthetic()
    triple_check()
