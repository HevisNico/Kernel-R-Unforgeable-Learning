#!/usr/bin/env python3
"""Finite ingredients for the degree-four forest theorem. No dense quartic rank claim."""
from itertools import permutations, combinations, product
from collections import Counter
from pathlib import Path
import json
import numpy as np


def permgroup(n, even=False):
    g=[x for x in permutations(range(n)) if not even or sum(x[i]>x[j] for i in range(n) for j in range(i+1,n))%2==0]
    ix={x:i for i,x in enumerate(g)}
    return np.array([[ix[tuple(a[b[i]] for i in range(n))] for b in g] for a in g],dtype=np.int16)


def rank(a,p):
    a=np.asarray(a,dtype=np.int16).copy()%p
    r=0
    for j in range(a.shape[1]):
        rows=np.flatnonzero(a[r:,j]);
        if not len(rows): continue
        i=r+int(rows[0]); a[[r,i]]=a[[i,r]]; a[r]=(a[r]*pow(int(a[r,j]),-1,p))%p
        if r+1<len(a): a[r+1:]=(a[r+1:]-a[r+1:,j:j+1]*a[r:r+1])%p
        r+=1
        if r==len(a): break
    return r


def private_rows(T, x, slot):
    q=len(T); r=np.zeros(((q-1)**2,q),dtype=np.int16)
    i=0
    for b in range(1,q):
        for c in range(1,q):
            args=[b,c]; args.insert(slot,x)
            for b0,c0,sign in [(b,c,1),(b,0,-1),(0,c,-1),(0,0,1)]:
                w=[b0,c0];w.insert(slot,x)
                r[i,T[T[w[0],w[1]],w[2]]]+=sign
            i+=1
    return r


def algebra_checks():
    out=[]
    for name,T in [('A5',permgroup(5,True)),('A4',permgroup(4,True)),('S3',permgroup(3)),('C3',np.fromfunction(lambda i,j:(i+j)%3,(3,3),dtype=int))]:
        q=len(T); orders=[]
        for x in range(q):
            y=x;k=1
            while y: y=T[y,x];k+=1
            orders.append(k)
        # All 60 shared letters for A5, all three positions. Row-rank
        # computations for each prime; reuse the exact same row matrix for primes.
        rr={p:Counter() for p in (2,3,5,7)}
        for x in range(q):
            for s in range(3):
                R=private_rows(T,x,s)
                for p in rr:
                    expected=q-1-{('A4',3):1,('S3',2):1,('C3',3):1}.get((name,p),0)
                    ids=np.random.default_rng(2900+100*x+3*s+p).choice(len(R),size=min(len(R),max(256,4*q)),replace=False)
                    rnk=rank(R[ids],p)
                    if rnk!=expected:rnk=rank(R,p)
                    rr[p][rnk]+=1
        # For Hom(G,F_p)=0 the rank is q-1; otherwise the deficiency is
        # dim Hom(G,F_p). These are independently known for these four groups.
        bad={('A4',3):1,('S3',2):1,('C3',3):1}
        for p,h in rr.items():
            assert h=={q-1-bad.get((name,p),0):3*q},(name,p,h)
        out.append(dict(group=name,order=q,shared_letter_position_cases=3*q,rank_histograms={str(p):dict(h) for p,h in rr.items()}));print(out[-1],flush=True)
    return out


def forest_patterns():
    # Generate every edge-labelled incidence-forest shape up to four lines,
    # up to relabelling of vertices and order of edge insertion. Each new line
    # is either disjoint or attached at one existing vertex. Every forest has
    # an insertion order of this form. Duplicate labelled shapes harmless.
    layer=[()]; counts=[]; special=Counter()
    for d in range(1,5):
        nxt=[]
        for H in layer:
            n=1+max((v for e in H for v in e),default=-1)
            nxt.append(H+((n,n+1,n+2),))
            nxt.extend(H+((v,n,n+1),) for v in range(n))
        layer=nxt; cases=0
        for H in layer:
            cnt=Counter(v for e in H for v in e)
            p=[sum(cnt[v]==1 for v in e) for e in H]
            comps=[]
            for e in H:
                x=set(e); merge=[c for c in comps if c&x];comps=[c for c in comps if not c&x];
                for c in merge:x|=c
                comps.append(x)
            ci=[next(i for i,c in enumerate(comps) if set(e)<=c) for e in H]
            for k in range(1,d+1):
                for O in combinations(range(d),k):
                    for l in range(k+1):
                        b=len({ci[i] for i in O}); P=sum(p[i] for i in O);cases+=1
                        # Necessary condition from the contracted forest of
                        # omitted-private hits. In a connected T, <=l hits.
                        if P>0 and P>l+b-1: continue
                        if len(comps)==1:
                            if P>l:continue
                            if 0 not in p:
                                assert all(p[i]==1 for i in O) and l==k
                                special['connected_internal_replacement']+=1
                            else:
                                assert d==4 and sorted(p)==[0,2,2,2]
                                assert any(p[i]==0 for i in O) and k<=2
                                assert k==1 or l==2
                                special['claw_candidate']+=1
                        else:
                            assert sorted(p)==[1,2,2,3] and k==l==1 and p[O[0]]==1,(H,p,O,l)
                            special['three_line_path_plus_singleton']+=1
        counts.append(dict(degree=d,generated_shapes=len(layer),omission_and_new_edge_count_cases=cases))
    return dict(counts=counts,surviving_necessary_cases=dict(special))


def claw_control():
    # Central output x1*x2*x3; first outer x1*a*b (same first slot).
    # Q = [y1^-1*y0=g] [y2=h] [y3=k] has an anchored degree-four part,
    # yet does not depend on x1 after substitution. Exhibit exact failure of
    # the nine-variable reset and a nonzero six-leaf reset for a small slice.
    T=permgroup(5,True); q=len(T); inv=np.array([np.where(row==0)[0][0] for row in T]);
    g,h,k=1,2,3
    def F(x):
        x1,x2,x3,a,b,c,d,e,f=x
        y0=T[T[x1,x2],x3];y1=T[T[x1,a],b];y2=T[T[x2,c],d];y3=T[T[x3,e],f]
        return int(T[inv[y1],y0]==g and y2==h and y3==k)
    def diff(x,ids):
        s=0
        for mask in range(1<<len(ids)):
            w=list(x)
            for j,i in enumerate(ids):
                if mask>>j&1:w[i]=0
            s+=(-1)**mask.bit_count()*F(w)
        return s
    # Set central letters e and search leaf choices. Nonzero D2 of each of
    # the three factors gives nonzero tensor product with all leaves varied.
    rows=private_rows(T,0,0); picks=[]
    for y in (int(inv[g]),h,k):
        a=np.flatnonzero(rows[:,y]%2);assert len(a);i=int(a[0]);picks.extend([i//(q-1)+1,i%(q-1)+1])
    x=[1,0,0]+picks
    six=diff(x,list(range(3,9)));nine=diff(x,list(range(9)))
    assert six%2==1 and nine==0
    # Verify the full top output component of Q is not zero over every
    # listed field: mixed difference of the ratio factor at y0=g,y1=g.
    # Search all two-coordinate probes; nonzero D2 follows from the rank.
    r=[]
    for p in (2,3,5,7):
        found=None
        for a,b in product(range(1,q),repeat=2):
            v=int(T[inv[b],a]==g)-int(a==g)-int(inv[b]==g)+int(0==g)
            if v%p:found=(a,b,v);break
        assert found is not None;r.append(dict(prime=p,ratio_probe=found))
    return dict(group='A5',input=x,six_leaf_difference=six,nine_variable_difference=nine,nonzero_anchored_quartic_probes=r)

if __name__=='__main__':
    ans=dict(forest=forest_patterns(),claw=claw_control(),algebra=algebra_checks())
    path=Path(__file__).with_name('Kernel-R-increment-29-claw-results.json');path.write_text(json.dumps(ans,indent=2)+'\n');print(json.dumps(ans,indent=2),flush=True)
