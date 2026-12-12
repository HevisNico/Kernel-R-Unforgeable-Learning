"""A linear 3-CNF obstruction. All routines use only the standard library."""
from collections import Counter
from itertools import combinations, product
from random import Random


def make_guard(seed):
    rng = Random(seed)
    guard = []
    for i, j in combinations(range(1,64), 2):
        k = i ^ j
        if j < k:
            mask = rng.randrange(1, 8)
            guard.append(tuple(t if mask & (1 << b) else -t
                               for b,t in enumerate((i,j,k))))
    return guard


def check_shape(clauses):
    counts = Counter(t for c in clauses for t in c)
    assert all(min(counts[t],counts[-t]) >= 2 for t in counts)
    pairs = [p for c in clauses for p in combinations(sorted(map(abs,c)),2)]
    assert len(set(pairs)) == 3*len(clauses)
    assert all(len(set(map(abs,c))) == 3 for c in clauses)


def linear_wrap(cs, guard):
    new = max([4]+[abs(t) for c in cs for t in c])+1
    out=[]
    def anchor():
        nonlocal new
        start = new - 1
        new += 63
        out.extend(tuple(v+start if v>0 else v-start for v in c) for c in guard)
        return start+1
    for c in cs:
        assert len(set(map(abs,c))) == len(c) == 3
        arms = list(range(new,new+3))
        new += 3
        out.append(tuple(-t for t in arms))
        for t,v in zip(arms,c):
            out.append((v,t,-anchor()))
    return out


def base(j):
    return [(k if j & (1 << (k-1)) else -k, a*5, b*6)
            for k,a,b in product(range(1,5),(-1,1),(-1,1))]



def dense_ring(cs):
    """Join consecutive original variables with 8-point incidence structures."""
    names=sorted({abs(t) for c in cs for t in c})
    assert len(names)>=3
    fresh=max(names+[4])+1
    out=list(cs)
    for x,y in zip(names,names[1:]+names[:1]):
        p=[x,fresh,fresh+1,fresh+2,y,fresh+3,fresh+4,fresh+5]
        fresh+=6
        out.extend((-p[i],p[(i+1)%8],p[(i+3)%8]) for i in range(8))
    return out


def degree_four_ring(cs):
    """A finite failure for the combined cutoff. The two ports lie in group A."""
    names=sorted({abs(t) for c in cs for t in c})
    assert len(names)>=3
    fresh=max(names+[4])+1
    out=list(cs)
    for x,y in zip(names,names[1:]+names[:1]):
        p=[x,y]+list(range(fresh,fresh+13))
        fresh+=13
        for t in range(4):
            for i in range(5):
                clause=(p[i],p[5+(i+t)%5],p[10+(i+2*t)%5])
                out.append(tuple(-v if u==t else v for u,v in enumerate(clause)))
    return out
