"""Majority on four-mask relations, then affine elimination and SAT verification."""
from collections import Counter, defaultdict
from itertools import combinations


def observed(formula):
    """The sign of each nonzero cubic coefficient, represented as an XOR bit."""
    c=Counter()
    for row in formula:
        if len(row)!=3 or len(set(map(abs,row)))!=3 or 0 in row:
            raise ValueError("use proper triples")
        c[tuple(sorted(map(abs,row)))]+= 1 if sum(t<0 for t in row)%2 else -1
    return {S:int(a<0) for S,a in c.items() if a}


def majority(signs):
    """Use only the public incidences, with no supplied group coordinates."""
    around=defaultdict(list)
    for S in signs:
        for i in S:
            around[i].append(S)
    out={}
    counts={}
    for S in signs:
        a,b,c=S
        M=set(S)
        # One other triple through each point of S. The other three points
        # form a triangle. Count each such triple of triples exactly once.
        rest={}
        for i in S:
            rest[i]={tuple(j for j in T if j!=i):signs[T] for T in around[i]
                     if len(M.intersection(T))==1}
        by_point=defaultdict(list)
        for (u,v),sgn in rest[b].items():
            by_point[u].append((v,sgn))
            by_point[v].append((u,sgn))
        total=bad=0
        for (u,v),sa in rest[a].items():
            for joint,left in ((u,v),(v,u)):
                for right,sb in by_point[joint]:
                    if left==right:
                        continue
                    sc=rest[c].get(tuple(sorted((left,right))))
                    if sc is not None:
                        total+=1
                        bad+=sa^sb^sc
        counts[S]=(total,bad)
        out[S]=signs[S] if 2*bad==total else int(2*bad>total)
    return out,counts


def affine(eqs, vs):
    """Return one bit-vector solution and a nullspace basis, or None."""
    labels={v:1<<i for i,v in enumerate(vs)}
    pivots={}
    for key,b in eqs.items():
        row=sum(labels[v] for v in key)
        while row:
            lead=row.bit_length()-1
            if lead not in pivots:
                pivots[lead]=(row,b)
                break
            prev,t=pivots[lead]
            row^=prev
            b^=t
        if not row and b:
            return None
    def fill(x,homogeneous):
        for lead in sorted(pivots):
            row,b=pivots[lead]
            if ((row&x).bit_count()%2) ^ (0 if homogeneous else b):
                x^=1<<lead
        return x
    return fill(0,False),[fill(1<<j,True) for j in range(len(vs)) if j not in pivots]


def recover(formula):
    """A failure here is an abstention. Only a verified witness is returned."""
    vs=sorted({abs(t) for row in formula for t in row})
    signs=observed(formula)
    lab,_=majority(signs)
    sol=affine(lab,vs)
    if sol is None:
        return None
    base,dirs=sol
    if (1<<len(dirs))>4*len(vs):
        return None
    x=base
    for i in range(1<<len(dirs)):
        if i:
            x ^= dirs[(i&-i).bit_length()-1]
        word={v:(x>>j)&1 for j,v in enumerate(vs)}
        if all(any(word[abs(t)]^int(t<0) for t in c) for c in formula):
            return word
    return None
