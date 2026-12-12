#!/usr/bin/env python3
"""Finite checks only; see increment 28 for asymptotic proofs.
Requires Python 3 and numpy. Practical sample constants do not certify
separation for every A5 assignment at the tested sizes.
"""
from itertools import permutations, product, combinations
from collections import Counter
from pathlib import Path
from random import Random
import json, math, numpy as np

G=[p for p in permutations(range(5)) if sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0]
q=len(G); idx={g:i for i,g in enumerate(G)}; e=idx[tuple(range(5))]
M=np.array([[idx[tuple(g[h[i]] for i in range(5))] for h in G] for g in G],dtype=np.uint8)
I=np.array([np.where(row==e)[0][0] for row in M],dtype=np.uint8)
assert q==60 and e==0

def pw(T,x,k):
    p=np.zeros_like(x)
    for _ in range(k): p=T[p,x]
    return p

def ev(T,W,H):
    H=np.asarray(H,dtype=np.int64)
    y=np.zeros((len(H),) if W.ndim==1 else (len(W),len(H)),dtype=np.uint8)
    for p in range(H.shape[1]): y=T[y,W[H[:,p]] if W.ndim==1 else W[:,H[:,p]]]
    return y

def complete_checks():
    W=np.array(list(product(range(q),repeat=2)),dtype=np.uint8); out=[]
    C=np.fromfunction(lambda a,b:(a+b)%q,(q,q),dtype=int).astype(np.uint8)
    for name,T in [('A5',M),('C60',C)]:
        for k in (3,4,5,6,7,11):
            H=list(product(range(2),repeat=k)); P=[(0,)*k]+[tuple(int(i==p) for i in range(k)) for p in range(k)]
            A=np.unique(ev(T,W,H),axis=0,return_inverse=True)[1]
            B=np.unique(ev(T,W,P),axis=0,return_inverse=True)[1]
            count=len(set(A)); mx=max(Counter(A).values())
            assert len(set(zip(A,B)))==count==len(set(B)) and mx<=q
            if math.gcd(k,30 if name=='A5' else 60)==1: assert count==q*q
            out.append(dict(group=name,arity=k,all_words=len(H),probe_words=len(P),assignments=len(W),classes=count,max_fibre=mx))
    return out

def coset_checks():
    x=np.repeat(np.arange(q),q); y=np.tile(np.arange(q),q); out=[]
    for k in (3,4,5,6,7,11):
        good=np.where(pw(M,x,k)==pw(M,y,k))[0]; subgroups=set(); hist=Counter()
        for i in good:
            g,h=int(x[i]),int(y[i]); safe=np.ones(q*q,dtype=bool); K=np.ones(q,dtype=bool)
            for p in range(k):
                gp=int(pw(M,np.array(g),p)); hp=int(pw(M,np.array(h),p))
                gt=int(pw(M,np.array(g),k-1-p)); ht=int(pw(M,np.array(h),k-1-p))
                safe &= (M[M[gp,x],gt]==M[M[hp,y],ht])
                c=M[I[hp],gp]; K &= (M[:,c]==M[c,:])
            sub=tuple(np.where(K)[0].tolist()); subgroups.add(sub); hist[len(sub)]+=1
            expect=np.zeros(q*q,dtype=bool)
            for v in sub: expect[q*int(M[v,g])+int(M[v,h])]=True
            assert np.array_equal(safe,expect)
            if math.gcd(k,30)==1: assert g==h and np.array_equal(safe,x==y)
        for sub in subgroups:
            assert e in sub and set(M[np.ix_(sub,sub)].ravel()).issubset(sub) and set(I[list(sub)]).issubset(sub)
        out.append(dict(arity=k,admissible_anchor_types=len(good),pair_type_checks=len(good)*q*q,distinct_subgroups=len(subgroups),subgroup_size_histogram=dict(sorted(hist.items()))))
    return out

def choose_sample(n,k,A,d,cap,rng):
    load=np.zeros(n,dtype=int); first=[]; rejected=0; used=0
    for _ in range(8*A*n):
        if len(first)==A*n: break
        h=tuple(rng.sample(range(n),k)); used+=1
        if max(load[list(h)])>=cap: rejected+=1; continue
        first.append(h); load[list(h)]+=1
    assert len(first)==A*n
    buckets={(v,p):[] for v in range(n) for p in range(k)}
    pool_size=math.ceil(12*k*n*math.log(n*k+1))
    for _ in range(pool_size):
        h=tuple(rng.sample(range(n),k)); p=rng.randrange(k); buckets[(h[p],p)].append(h)
    roots={}; second=[]; nrootrej=0
    for (v,p),ls in buckets.items():
        take=[]
        for h in ls:
            others=[x for i,x in enumerate(h) if i!=p]
            if max(load[others])>=cap: nrootrej+=1; continue
            take.append(h); load[others]+=1
            if len(take)==d: break
        assert len(take)==d, (v,p,len(take))
        roots[(v,p)]=take; second+=take
    H=np.array(first+second,dtype=np.int64); deg=np.bincount(H.ravel(),minlength=n)
    assert np.array_equal(deg,load+d*k) and deg.max()<=cap+d*k and len(H)==(A+d*k)*n
    return H, roots, dict(first_pool_used=used,first_rejected=rejected,root_pool_size=pool_size,root_rejected=nrootrej,root_bucket_min=min(map(len,buckets.values())),maximum_degree=int(deg.max()),cap=cap,average_degree=float(deg.mean()))

def rooted_check(n,k,roots):
    masks={(v,p):[sum(1<<x for x in h if x!=v) for h in ls] for (v,p),ls in roots.items()}; checked=Counter(); failures=Counter()
    for d in (1,2):
        for D in combinations(range(n),d):
            dm=sum(1<<v for v in D)
            for s in [-1]+[v for v in range(n) if v not in D]:
                sm=0 if s<0 else 1<<s; bad=True
                for v in D:
                    rest=(dm^(1<<v))|sm
                    if all(any((a&rest)==0 for a in masks[v,p]) for p in range(k)):
                        bad=False; break
                key=f'd={d},s={int(s>=0)}'; checked[key]+=1; failures[key]+=int(bad)
    return dict(checked=dict(checked),failures={key:failures[key] for key in checked})

def samples():
    out=[]
    for n in (40,80,160):
        k=7; A=8; d=6; cap=325; rng=Random(2810+n)
        H,roots,diag=choose_sample(n,k,A,d,cap,rng); ns=nfar=0; mins=minfar=len(H)
        for _ in range(24):
            z=np.array([rng.randrange(q) for _ in range(n)],dtype=np.uint8); y=ev(M,z,H)
            for _ in range(8):
                v=rng.randrange(n); s=rng.randrange(n-1); s+=s>=v
                w=z.copy(); w[v]=(int(w[v])+rng.randrange(1,q))%q; w[s]=(int(w[s])+rng.randrange(q))%q
                mask=~(H==s).any(axis=1); dvis=int(np.count_nonzero(ev(M,w,H)[mask]!=y[mask]))
                assert dvis>0; mins=min(mins,dvis); ns+=1
            w=np.array([rng.randrange(q) for _ in range(n)],dtype=np.uint8); s=rng.randrange(n)
            mask=~(H==s).any(axis=1); dvis=int(np.count_nonzero(ev(M,w,H)[mask]!=y[mask]))
            assert dvis>0; minfar=min(minfar,dvis); nfar+=1
        r=dict(n=n,k=k,first_factor=A,root_copies=d,selected_scopes=len(H),single_defect_puncture_trials=ns,minimum_visible_single_defect_mismatches=mins,random_pair_puncture_trials=nfar,minimum_visible_random_pair_mismatches=minfar,**diag)
        if n<=80: r['exact_small_rooted_set_check']=rooted_check(n,k,roots)
        out.append(r); print('sample',r,flush=True)
    return out

def star_check():
    orders=[]
    for x in range(q):
        j=1; v=x
        while v!=e: v=int(M[v,x]); j+=1
        orders.append(j)
    h3=orders.index(3); h5=orders.index(5)
    table={(int(M[M[I[z],h3],z]),int(M[M[I[z],h5],z])):z for z in range(q)}; assert len(table)==q
    checks=0
    for z in range(q):
        P=np.arange(q)[:,None]; Q=np.arange(q)[None,:]; yf=M[z,Q]; yl=M[P,z]; obs=[]
        for h in (h3,h5):
            zp=M[h,z]; assert np.array_equal(M[zp,Q],M[h,yf]); kk=M[I[yl],M[P,zp]]
            assert np.all(kk==M[M[I[z],h],z]); obs.append(int(kk[0,0]))
        assert table[tuple(obs)]==z; checks+=q*q
    return dict(h3=h3,h5=h5,conjugation_code_size=len(table),prefix_suffix_letter_cases=checks)

if __name__=='__main__':
    out=dict(complete_words=complete_checks(),coset_tables=coset_checks())
    print('complete-word controls',len(out['complete_words']),'coset comparisons',sum(x['pair_type_checks'] for x in out['coset_tables']),flush=True)
    out['star_read']=star_check(); print('star',out['star_read'],flush=True)
    out['samples']=samples()
    path=Path(__file__).with_name('Kernel-R-increment-28-linear-core-results.json'); path.write_text(json.dumps(out,indent=2)+'\n'); print('written',path,flush=True)
