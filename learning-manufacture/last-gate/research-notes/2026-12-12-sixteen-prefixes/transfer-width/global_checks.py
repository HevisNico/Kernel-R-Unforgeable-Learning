"""Parity relations between clause blocks. Python 3.10+, standard library.
Input variables are consecutive from one. Words are packed integers.
No failure of a sufficient test is interpreted as unsatisfiability.
"""
from collections import defaultdict
from itertools import combinations
from math import isqrt
import damage_lists as dl


def bits(x):
    while x:
        e=x&-x
        yield e
        x^=e


def row(c):
    return sum(1<<(abs(v)-1) for v in c), 1 ^ (sum(v<0 for v in c)&1)


class System:
    """Incremental elimination with a rollback log. Proof masks are optional."""
    def __init__(self):
        self.piv={}
        self.log=[]

    def add(self,a,b,proof=0):
        while a:
            h=a.bit_length()-1
            prev=self.piv.get(h)
            if prev is None:
                self.piv[h]=(a,b,proof)
                self.log.append(h)
                return True,0
            x,y,z=prev
            a^=x
            b^=y
            proof^=z
        return not b,proof

    def checkpoint(self):
        return len(self.log)

    def rollback(self,size):
        while len(self.log)>size:
            del self.piv[self.log.pop()]

    def word(self):
        out=0
        for h in sorted(self.piv):
            a,b,_=self.piv[h]
            if ((a&out).bit_count()&1)^b:
                out |= 1<<h
        return out


class Partition:
    def __init__(self,n):
        self.uf=list(range(n))

    def root(self,i):
        while self.uf[i]!=i:
            self.uf[i]=self.uf[self.uf[i]]
            i=self.uf[i]
        return i

    def union(self,i,j):
        i,j=self.root(i),self.root(j)
        if i!=j:
            self.uf[max(i,j)]=min(i,j)


def relation_blocks(F):
    """Find all weight-four relations in a linear triple system.
    For non-linear systems use singletons as a safe fallback.
    """
    dl.validate(F)
    rows=list(map(row,F))
    stars=defaultdict(list)
    used=set()
    for i,(mask,rhs) in enumerate(rows):
        for x,y in combinations(bits(mask),2):
            if (x|y) in used:
                return [[j] for j in range(len(rows))],None
            used.add(x|y)
        for e in bits(mask):
            stars[e].append(i)
    part=Partition(len(rows))
    count=[0]*len(rows)
    previous={}
    bad=0
    for incident in stars.values():
        for i,j in combinations(incident,2):
            m=rows[i][0]^rows[j][0]
            # Count a relation only in the pairing of the two earliest rows.
            old=previous.setdefault(m,[])
            for u,v in old:
                quad=sorted((i,j,u,v))
                if sorted((i,j))!=quad[:2] and sorted((u,v))!=quad[:2]:
                    continue
                bad += rows[i][1]^rows[j][1]^rows[u][1]^rows[v][1]
                for t in quad:
                    count[t]+=1
                    part.union(quad[0],t)
            old.append((i,j))
    by_root=defaultdict(list)
    for i in range(len(rows)):
        by_root[part.root(i)].append(i)
    return list(by_root.values()),dict(checks=sum(count)//4,bad=bad,
                                       min_votes=min(count),max_votes=max(count))


def rank_summary(F, blocks):
    rows=list(map(row,F))
    global_sys=System()
    total_rank=0
    locally_ok=True
    globally_ok=True
    for B in blocks:
        local=System()
        for i in B:
            locally_ok &= local.add(*rows[i])[0]
            globally_ok &= global_sys.add(*rows[i])[0]
        total_rank+=local.checkpoint()
    return dict(blocks=len(blocks),local_rank=total_rank,
                global_rank=global_sys.checkpoint(),
                defect=total_rank-global_sys.checkpoint(),
                local_ok=locally_ok,global_ok=globally_ok)


def weighted(F,blocks,weights):
    """Satisfy the parity equations of each compatible block, in weight order."""
    rows=list(map(row,F))
    order=sorted(range(len(blocks)),key=lambda t:-sum(weights[i] for i in blocks[t]))
    H=System()
    rejected=[]
    for t in order:
        cp=H.checkpoint()
        for i in blocks[t]:
            if not H.add(*rows[i])[0]:
                H.rollback(cp)
                rejected.append(t)
                break
    return H.word(),rejected


def one_release(F,blocks):
    """Try one block with literal pins in place of its parity equations."""
    rows=list(map(row,F))
    H=System()
    for i,(a,b) in enumerate(rows):
        ok,proof=H.add(a,b,1<<i)
        if not ok:
            break
    else:
        word=H.word()
        assert not dl.missed(F,word)
        return word,None
    touched={e.bit_length()-1 for e in bits(proof)}
    # Every block that could remove this contradiction must be touched.
    for t,B in enumerate(blocks):
        if not touched.intersection(B):
            continue
        H=System()
        remove=set(B)
        if not all(H.add(a,b)[0] for i,(a,b) in enumerate(rows) if i not in remove):
            continue
        # First try the affine solution, then pin all literals on one side.
        word=H.word()
        if not dl.missed(F,word):
            return word,t
        vs={abs(l) for i in B for l in F[i]}
        start=F[B[0]]
        for x in map(abs,start):
            neighbors={abs(l) for i in B if any(abs(s)==x for s in F[i])
                       for l in F[i] if abs(l)!=x}
            side=vs-neighbors
            cp=H.checkpoint()
            for i in B:
                lits=[l for l in F[i] if abs(l) in side]
                if len(lits)!=1:
                    break
                l=lits[0]
                if not H.add(1<<(abs(l)-1),int(l>0))[0]:
                    break
            else:
                word=H.word()
                if not dl.missed(F,word):
                    return word,t
            H.rollback(cp)
    return None,None


def produce(F,k,r=3,*,exact=True,compare=True,alpha=None):
    """Use a rank-based response inside the row-weight algorithm.
    The optional comparison includes the baseline responses in damage_lists.
    """
    if k<=0 or r not in (1,3):
        raise ValueError('invalid length or block type')
    n=dl.validate(F)
    blocks,_=relation_blocks(F)
    if alpha is None:
        alpha=dl.anchor(F)
    extra=set(dl.missed(F,alpha))
    loads=[[0]*(r+int(j in extra)) for j in range(len(F))]
    s=sum(map(len,loads))
    h=isqrt((k-1)//s.bit_length())+1
    best=one_release(F,blocks)[0] if exact else None
    groups=dl.classes(F) if compare and best is None else None
    cache={}
    words=[]
    faults=[]
    for _ in range(k):
        if best is not None:
            word=best
        else:
            mins=[min(v) for v in loads]
            lo,hi=min(mins),max(mins)
            weights=tuple((h+1)**(t-lo)*h**(hi-t) for t in mins)
            if weights not in cache:
                x,_=weighted(F,blocks,weights)
                candidates=[x,alpha]
                if compare:
                    candidates.append(dl.answer(F,weights,groups,n))
                def cost(word):
                    return sum(weights[j] for j in dl.missed(F,word))
                cache[weights]=min(candidates,key=cost)
            word=cache[weights]
        miss=dl.missed(F,word)
        if not miss:
            words=[word]*k
            faults=[{} for _ in range(k)]
            loads=[[0]*len(v) for v in loads]
            break
        local={}
        for i in miss:
            p=loads[i].index(min(loads[i]))
            loads[i][p]+=1
            local[i]=p
        words.append(word)
        faults.append(local)
    return dict(words=words,faults=faults,loads=loads,w=max(map(max,loads)),
                r=r,k=k,s=s,alpha=alpha)


def combined(F,k,*,exact=True,compare=True):
    """Compile both lists and select a table using the signed row cost."""
    import anchored as e
    inst=e.compile_formula(F,k=k)
    alpha=sum(v<<(x-1) for x,v in inst['alpha'].items())
    best=None
    for r in (3,1):
        plan=produce(F,k,r,exact=exact,compare=compare,alpha=alpha)
        words=[{x:dl.literal(x,y) for x in inst['vs']} for y in plan['words']]
        table,A=e.realize(inst,words)
        width=max(map(len,A))
        if r==3:
            assert width==plan['w']
        if best is None or width<best[0]:
            best=(width,r,table,A)
    return inst,best
