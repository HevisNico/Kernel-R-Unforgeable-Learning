"""Finite independent checks and optional comparison to the repository M2 step."""
from collections import Counter
from itertools import product, combinations
import hashlib
from pathlib import Path
from random import Random
import runpy
import sys
from record import board, clauses, evaluate, incidence, leaks, orders, possible, run

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ref=None
if len(sys.argv)>1:
    path=Path(sys.argv[1]).resolve()
    assert hashlib.sha256(path.read_bytes()).hexdigest()=='693c67532fbdd826d6fed5d329b79baa94b270efb2b8c803d6e7111e167f4924'
    ref=runpy.run_path(str(path))['run']

def orientations(n):
    return product((0,1),repeat=n)

def ok(cnf,bits):
    return all(any(bits[abs(t)-1]==int(t>0) for t in c) for c in cnf)

def code(pairs,end):
    return {(p,q):int((p in end)!=(q in end)) for p,q in pairs}

def agrees(vis,end):
    return all((p in end)==v for p,v in vis.items())

def small():
    rng=Random(613)
    checks=solves=0
    for _ in range(2500):
        k=rng.randint(1,6)
        sizes=[2]+[rng.randint(1,2) for _ in range(k-1)]
        total=sum(sizes)
        lessons=[[] for _ in range(total)]
        # Place each contact in one or two distinct lessons.
        for p in range(rng.randint(1,3*total)):
            available=[i for i,l in enumerate(lessons) if len(l)<3]
            if not available:
                break
            for i in rng.sample(available,rng.randint(1,min(2,len(available)))):
                lessons[i].append(p)
        for i,l in enumerate(lessons):
            if not l:
                l.append(100+i)
        it=iter(lessons)
        blocks=[tuple(tuple(next(it)) for _ in range(b)) for b in sizes]
        pins=list(incidence(blocks))
        runs={x:run(blocks,x) for x in orientations(sizes.count(2))}
        flags,end=rng.choice(list(runs.values()))
        if rng.randrange(3)==0:
            s=rng.randrange(len(flags))
            flags=flags[:s]+(1-flags[s],)+flags[s+1:]
        visible={p:int(p in end) for p in pins if rng.randrange(2)}
        if visible and rng.randrange(3)==0:
            visible[rng.choice(list(visible))]^=1
        for width in (2,1):
            for block in blocks:
                for lesson in block:
                    extra=sorted(set(lesson)-set(visible))[width:]
                    visible.update({p:int(p in end) for p in extra})
            for parity in ([{},code(leaks(blocks,visible),end)] if width==2 else [{}]):
                if parity and rng.randrange(3)==0:
                    parity[rng.choice(list(parity))]^=1
                n,formula=clauses(blocks,flags,visible,parity)
                good=set()
                for x,(f,e) in runs.items():
                    match=f==flags and agrees(visible,e) and parity==code(parity,e)
                    assert ok(formula,x)==match
                    if match:
                        good.add(x[0])
                    checks+=1
                if width==1 or parity or not leaks(blocks,visible):
                    assert possible(n,formula)==good
                    solves+=1
    print('2500 irregular schedules,',checks,'history comparisons,',solves,'2-SAT comparisons')

def shape(blocks,visible):
    deg=incidence(blocks)
    seen=set()
    for block in blocks:
        assert len(block)==2 and len(set(block[0]) & set(block[1]))==1
        for lesson in block:
            assert len(lesson)==3 and len(set(lesson)-set(visible))<=2
            for pq in combinations(sorted(lesson),2):
                assert pq not in seen
                seen.add(pq)
    assert max(map(len,deg.values()))==2 and all(visible.values())

def openings(flow,n,cnf):
    """Apply the regular construction to the actual record clauses."""
    triples=[]
    for c in cnf:
        assert len(c)<=3
        if not c:
            triples.extend([(1,1,1),(-1,-1,-1)])
        else:
            triples.append(c+(c[0],)*(3-len(c)))
    groups=flow['compile_graph'](n,triples,marked=1)
    return flow['possible'](groups)


def hard():
    flow=runpy.run_path(str(Path(__file__).resolve().parents[1]/'two-flows'/'regular_m2.py'))
    counts=Counter()
    trials=matches=0
    # Includes repeated and complementary inputs, both output signs, all wrong labels.
    for a,b,out in product((1,-1,2,-2),(1,-1,2,-2),(3,-3)):
        gates=[(a,b)]
        blocks,f,v,labels=board(2,gates,out)
        shape(blocks,v)
        n,cnf=clauses(blocks,f,v)
        want=set()
        for u in orientations(2):
            accept,z=evaluate(u,gates,out)
            if accept:
                want.add(tuple(z[i] for i in labels))
        observed=set()
        for x in orientations(n):
            flags,end=run(blocks,x)
            if ref:
                e,steps=ref(list(orders(blocks,x)))
                assert e==end and tuple(int(not s) for s in steps)==flags
            match=flags==f and agrees(v,end)
            assert match==(x in want)==ok(cnf,x)
            if match:
                observed.add(x[0])
                matches+=1
                h=code(leaks(blocks,v),end)
                assert x[0] in possible(*clauses(blocks,f,v,h))
            trials+=1
        assert openings(flow,n,cnf)==observed
        counts[''.join(map(str,sorted(observed))) or '-']+=1
    print('Regular openings compared with direct replay',dict(sorted(counts.items())))
    print('32 signed one-gate boards,',trials,'unfiltered orientations,',matches,'matching histories')
    print('Repository M2 comparison',ref is not None)

def example():
    # (x or y) and (x or not y) forces x, permits either y.
    gates=[(1,2),(1,-2),(-3,-4)]
    blocks,f,v,labels=board(2,gates,-5)
    shape(blocks,v)
    n,cnf=clauses(blocks,f,v)
    good=[]
    for x in orientations(n):
        flags,end=run(blocks,x)
        match=f==flags and agrees(v,end)
        assert match==ok(cnf,x)
        if match:
            good.append(x)
            h=code(leaks(blocks,v),end)
            assert possible(*clauses(blocks,f,v,h))=={1}
    assert len(good)==2 and all(x[0] for x in good)
    print('Forced example',n,'pairs,',2**n,'orientations, two compatible, first bit 1')
    # One-bit boundary. On x OR y an accepted history need not determine x.
    blocks,f,v,labels=board(2,[(1,2)],3)
    for u in ((0,1),(1,0),(1,1)):
        accept,z=evaluate(u,[(1,2)],3)
        x=tuple(z[i] for i in labels)
        ff,e=run(blocks,x)
        h=code(leaks(blocks,v),e)
        ans=possible(*clauses(blocks,f,v,h))
        assert ans==({1} if u==(1,1) else {0,1})
        print('OR inputs',u,'terminal parity',next(iter(h.values())),'possible first bits',sorted(ans))

def larger():
    rng=Random(41)
    passed=0
    for _ in range(50):
        gates=[]
        for j in range(6,23):
            gates.append(tuple(rng.choice((1,-1))*rng.randrange(1,j) for _ in range(2)))
        blocks,f,v,labels=board(5,gates,22)
        shape(blocks,v)
        d={}
        for u in orientations(5):
            accept,z=evaluate(u,gates,22)
            ff,e=run(blocks,tuple(z[i] for i in labels))
            assert ff==f and agrees(v,e)==bool(accept)
            if accept:
                h=tuple(sorted(code(leaks(blocks,v),e).items()))
                d.setdefault(h,set()).add(u[0])
                passed+=1
        for h,answers in d.items():
            assert possible(*clauses(blocks,f,v,dict(h)))==answers
    print('50 shared circuits of 17 gates, 1600 forward inputs,',passed,'accepted')

if __name__=='__main__':
    small()
    hard()
    example()
    larger()
