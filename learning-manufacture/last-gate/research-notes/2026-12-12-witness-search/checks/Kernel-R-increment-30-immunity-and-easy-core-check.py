#!/usr/bin/env python3
"""Finite checks of the local ingredients of increment 30.
Not a dense global AI rank computation or a general circuit lower-bound test.
"""
from itertools import permutations, product, combinations
from collections import Counter
from pathlib import Path
import json, random
import numpy as np


def group(n,even=False):
    g=[x for x in permutations(range(n)) if not even or sum(x[i]>x[j] for i in range(n) for j in range(i+1,n))%2==0]
    ix={x:i for i,x in enumerate(g)}
    return np.array([[ix[tuple(a[b[i]] for i in range(n))] for b in g] for a in g],dtype=np.int16)


def inverse(T):
    return np.array([np.flatnonzero(row==0)[0] for row in T],dtype=np.int16)


def rank(M,p):
    M=np.asarray(M,dtype=np.int16).copy()%p
    r=0
    for j in range(M.shape[1]):
        rows=np.flatnonzero(M[r:,j])
        if not len(rows):continue
        i=r+int(rows[0]); M[[r,i]]=M[[i,r]]; M[r]=M[r]*pow(int(M[r,j]),-1,p)%p
        if r+1<len(M):M[r+1:]=(M[r+1:]-M[r+1:,j:j+1]*M[r:r+1])%p
        r+=1
        if r==len(M):break
    return r


def word(T,x):
    v=0
    for a in x:v=int(T[v,a])
    return v


def basis(L,q,d):
    return [(I,v) for r in range(d+1) for I in combinations(range(L),r) for v in product(range(1,q),repeat=r)]


def evmat(X,B):
    M=np.ones((len(X),len(B)),dtype=np.int16)
    for i,(I,v) in enumerate(B):
        if I:M[:,i]=np.all(X[:,I]==np.array(v),axis=1)
    return M


def fiber_rows(T,L):
    q=len(T);X=np.array(list(product(range(q),repeat=L-1)),dtype=np.int16)
    g=np.zeros(len(X),dtype=np.int16)
    for j in range(L-1):g=T[g,X[:,j]]
    return np.column_stack((X,inverse(T)[g]))


def fiber_rank_checks(Ts):
    rng=np.random.default_rng(3001);out=[]
    for name,p,L,d in [('A5',p,3,1) for p in (2,3,5,7)]+[('C3',2,6,2),('S3',3,6,2),('C3',3,3,1),('S3',2,3,1),('A4',3,3,1)]:
        T=Ts[name];q=len(T); X=fiber_rows(T,L);B=basis(L,q,d);full=len(B)
        sub=X[rng.choice(len(X),size=min(len(X),max(512,2*full)),replace=False)]
        r=rank(evmat(sub,B),p); used=len(sub)
        if r<full:
            r=rank(evmat(X,B),p);used=len(X)
        bad=(name,p) in {('C3',3),('S3',2),('A4',3)}
        assert r==(full-1 if bad else full),(name,p,L,d,r,full)
        out.append(dict(group=name,prime=p,length=L,degree=d,columns=full,fiber_size=len(X),rank=r,rows_used=used))
        print('fiber',out[-1],flush=True)
    return out


def triple_partition(L,S):
    S=set(S); left=list(range(L));out=[]
    assert L==3*len(S)
    while left:
        found=None
        for i in range(len(left)-2):
            b=left[i:i+3]
            if sum(x in S for x in b)==1:
                found=i;break
        assert found is not None,(L,S,left)
        out.append(tuple(left[found:found+3]));del left[found:found+3]
    return out


def partitions(T):
    rng=random.Random(3010);out=[]; inv=inverse(T);q=len(T)
    for d in range(1,7):
        L=3*d;count=0
        for S in combinations(range(L),d):
            B=triple_partition(L,S);x=[0]*L
            for i,j,k in B:
                x[i]=rng.randrange(q);x[j]=rng.randrange(q);x[k]=int(inv[T[x[i],x[j]]])
            assert word(T,x)==0
            count+=1
        out.append(dict(degree=d,length=L,target_sets=count,product_one_assignments_checked=count))
    return out


def quotient_check(T,p,L=3,r=1,R=2):
    q=len(T); X=np.array(list(product(range(q),repeat=L)),dtype=np.int16)
    lookup={tuple(x):i for i,x in enumerate(X.tolist())};B=basis(L,q,r)
    g=np.zeros(len(X),dtype=np.int16)
    for j in range(L):g=T[g,X[:,j]]
    F=np.concatenate([(g==h)[:,None]*evmat(X,B) for h in range(1,q)],axis=1).astype(np.int16)
    # Anchored components of hidden degree >= R. Full components computed by reset differences.
    rows=[]
    for x in X:
        I=np.flatnonzero(x); k=len(I)
        if k<R:continue
        row=np.zeros(F.shape[1],dtype=np.int16)
        for mask in range(1<<k):
            w=x.copy()
            for i,j in enumerate(I):
                if mask>>i&1:w[j]=0
            row+=(-1)**mask.bit_count()*F[lookup[tuple(w)]]
        rows.append(row)
    rk=rank(np.array(rows),p)
    return dict(order=q,prime=p,L=L,coefficient_degree=r,quotient_cut=R,columns=F.shape[1],rank=rk)


def probe_cover_check():
    # 3-regular graph on 12 lines, with many short cycles. Shared variables
    # are graph edges. Hence every line subset has excess <= (3/2)|S|.
    m=12;kappa=8;d=4
    adj=set()
    for i in range(m):adj.add(tuple(sorted((i,(i+1)%m))));adj.add(tuple(sorted((i,(i+6)%m))))
    H=[[] for _ in range(m)];v=0
    for i,j in sorted(adj):H[i].append(v);H[j].append(v);v+=1
    for L in H:
        assert len(L)==3
        while len(L)<kappa:L.append(v);v+=1
    H=[set(L) for L in H]
    subsets={s:[(T,set().union(*(H[j] for j in T))) for T in combinations(range(m),s)] for s in range(1,2*d+1)}
    for s,arr in subsets.items():
        for T,U in arr:assert 2*(kappa*s-len(U))<=3*s
    checks=0; probes=Counter()
    for s in range(1,d+1):
        for T,U in subsets[s]:
            e=kappa*s-len(U);R=(3*(s+1)-2*e)//2+1
            P={j:set(sorted(H[j]-set().union(*(H[i] for i in T if i!=j)))[:R]) for j in T}
            assert all(len(x)==R for x in P.values());probes[(s,R)]+=1
            for t in range(1,s+1):
                for T2,U2 in subsets[t]:
                    if T==T2:continue
                    assert any(not P[j]<=U2 for j in T if j not in T2),(T,T2,R)
                    checks+=1
    return dict(arity=kappa,line_count=m,hidden_vertices=v,a=1.5,degree=d,small_excess_sets=sum(map(len,subsets.values())),competing_support_checks=checks,probe_size_histogram=[dict(s=s,R=r,count=c) for (s,r),c in sorted(probes.items())])


def cluster_checks():
    rng=random.Random(3020);ans=[]
    for trial in range(4):
        n=16;kappa=3;d=4;C=[tuple(range(i,i+kappa)) for i in range(n-kappa+1)]
        used={tuple(sorted(s)) for s in C};R=[(0,3,4)];used.add((0,3,4))
        while len(R)<8:
            s=tuple(rng.sample(range(n),kappa));key=tuple(sorted(s))
            if key not in used:used.add(key);R.append(s)
        H=C+R;checked=stuck=0
        for l in range(1,d+1):
            for ids in combinations(range(len(H)),l):
                ct=Counter(x for i in ids for x in H[i]);checked+=1
                if 1 in ct.values():continue
                rr=[i for i in ids if i>=len(C)];cc=[i for i in ids if i<len(C)]
                assert rr;stuck+=1
                xs=[x for i in rr for x in H[i]]
                for i,x in enumerate(xs):assert any(i!=j and abs(x-y)<=kappa*len(cc) for j,y in enumerate(xs)),(ids,x)
        assert stuck>0
        ans.append(dict(trial=trial,sets_checked=checked,stuck_sets=stuck))
    return ans


def products_array(T,Z,scope):
    x=np.zeros(len(Z),dtype=np.int16)
    for i in scope:x=T[x,Z[:,i]]
    return x


def window_decoder(T):
    rng=random.Random(3030);q=len(T);inv=inverse(T);out=[]
    for kappa in (3,4):
        for trial in range(3):
            n=32+8*trial; C=[tuple(range(i,i+kappa)) for i in range(n-kappa+1)]; used={tuple(sorted(x)) for x in C};R=[]
            while len(R)<400:
                s=tuple(rng.sample(range(n),kappa));key=tuple(sorted(s))
                if key not in used:used.add(key);R.append(s)
            w=[rng.randrange(q) for _ in range(n)]; yc=[word(T,[w[i] for i in e]) for e in C];yr=[word(T,[w[i] for i in e]) for e in R]
            seeds=np.indices((q,)*(kappa-1),dtype=np.int16).reshape(kappa-1,-1).T
            Z=np.empty((len(seeds),n),dtype=np.int16);Z[:,:kappa-1]=seeds
            for j,y in enumerate(yc):
                p=products_array(T,Z,range(j,j+kappa-1));Z[:,j+kappa-1]=T[inv[p],y]
            assert len(Z)==q**(kappa-1)
            hist=[len(Z)]
            # Always check the full chosen prefix; the candidate set is independent of the suffix beyond it.
            for e,y in zip(R[:64],yr[:64]):
                Z=Z[products_array(T,Z,e)==y];hist.append(len(Z))
            assert len(Z)==1 and Z[0].tolist()==w,(kappa,trial,len(Z))
            pred=[word(T,[int(Z[0,i]) for i in e]) for e in R]
            assert pred==yr
            bad=yr.copy();bad[-1]=(bad[-1]+1)%q
            assert pred!=bad and bad[:64]==yr[:64]
            out.append(dict(group='A5',n=n,arity=kappa,seed_candidates=hist[0],prefix=64,candidate_counts=hist,YES_reconstructed=True,NO_rejected=True,NO_proof='unique candidate after unchanged prefix'))
            print('window',n,kappa,hist[:8],hist[-1],flush=True)
    return out


def main():
    Ts={'A5':group(5,True),'A4':group(4,True),'S3':group(3),'C3':np.fromfunction(lambda i,j:(i+j)%3,(3,3),dtype=int).astype(np.int16)}
    A=Ts['A5'];pows=[]
    for k in (7,11,17,31,37,43):
        vals=[word(A,[g]*k) for g in range(60)];assert len(set(vals))==60;pows.append(k)
    data=dict(fiber_ranks=fiber_rank_checks(Ts),noncrossing_partitions=partitions(A),quotient_maps=[],private_probe_cover=probe_cover_check(),window_cluster_controls=cluster_checks(),coprime_power_maps=pows,window_decoder=window_decoder(A))
    for name,p in [('C3',2),('S3',3),('C3',3)]:
        row=quotient_check(Ts[name],p);row['group']=name
        if (name,p)!=('C3',3):assert row['rank']==row['columns'],row
        else:assert row['rank']<row['columns'],row
        data['quotient_maps'].append(row)
    out=Path(__file__).with_name('Kernel-R-increment-30-immunity-and-easy-core-results.json');out.write_text(json.dumps(data,indent=2)+'\n');print('WROTE',out,flush=True)

if __name__=='__main__':main()
