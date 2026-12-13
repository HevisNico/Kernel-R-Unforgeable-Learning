"""Small reproducible A5 test. No host at this scale models the asymptotic theorem."""
from itertools import permutations
from random import Random

G=[p for p in permutations(range(5)) if sum(
    p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0]
mul=[[G.index(tuple(a[b[i]] for i in range(5))) for b in G] for a in G]
inv=[row.index(0) for row in mul]
assert len(G)==60 and G[0]==tuple(range(5))


def product(row,z):
    p=0
    for i in row:
        p=mul[p][z[i]]
    return p


def bit(mask,p):
    return (mask & p).bit_count()%2


def record(rows,masks,z):
    end=[]
    taps=[]
    for row,r in zip(rows,masks):
        p=product(row[:-1],z)
        taps.append(bit(r,p))
        end.append(mul[p][z[row[-1]]])
    return end,taps


def initial(n,rows,end,masks,taps):
    """The inference routine has no access to the actual prefix."""
    dist=[[0]*60 for _ in range(n)]
    for row,y,r,t in zip(rows,end,masks,taps):
        d=dist[row[-1]]
        for a in range(60):
            d[a]+=bit(r,mul[y][inv[a]])!=t
    return [min(range(60),key=d.__getitem__) for d in dist]


def correct(n,rows,end,guess):
    votes=[[0]*60 for _ in range(n)]
    for row,y in zip(rows,end):
        p=product(row[:-1],guess)
        votes[row[-1]][mul[inv[p]][y]]+=1
    return [max(range(60),key=v.__getitem__) for v in votes]


def test():
    # The algebraic mask check enumerates every possible public product.
    for y in range(60):
        for a in range(60):
            assert mul[mul[y][inv[a]]][a]==y
        assert len({mul[y][inv[a]] for a in range(60)})==60
    assert all(sum(bit(r,d) for r in range(64))==32 for d in range(1,64))
    print('60 products x 60 candidates, 63 nonzero differences x 64 masks checked')
    # For a finite control, sample a fixed number of rows ending at each position.
    # This is deliberately stratified, unlike the random host theorem.
    rng=Random(513)
    n,k=120,256
    z=list(range(60))*2
    rng.shuffle(z)
    rows=[]
    for i in range(n):
        other=[j for j in range(n) if i!=j]
        rows.extend(tuple(rng.sample(other,8))+(i,) for _ in range(k))
    masks=[rng.randrange(64) for _ in rows]
    end,taps=record(rows,masks,z)
    assert end==[product(row,z) for row in rows]
    a=initial(n,rows,end,masks,taps)
    assert a==z
    print('Stratified test. 120 letters, 256 rows each, 30720 passive bits. Clean recovery exact.')
    # Forge the readings for four whole groups. This stresses correction,
    # beyond the theorem's error budget, on one finite example only.
    noisy=taps.copy()
    for j in range(4*k):
        fake=(z[rows[j][-1]]+1)%60
        noisy[j]=bit(masks[j],mul[end[j]][inv[fake]])
    b=initial(n,rows,end,masks,noisy)
    c=correct(n,rows,end,b)
    assert sum(x!=y for x,y in zip(b,z))==4 and c==z
    print('Changed taps',sum(a!=b for a,b in zip(noisy,taps)),
          'incorrect letters before correction 4, after correction 0.')
    assert correct(n,rows,end,z)==z

if __name__=='__main__':
    test()
