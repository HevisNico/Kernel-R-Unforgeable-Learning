"""Finite checks for the two-chunk decoder and distinct word functions.
The circuit-counting lower bound and connectivity estimates are paper proofs.
Requires Python 3 and NumPy. No circuit synthesis or superlinear bound claimed.
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import json, math
import numpy as np

G = [p for p in permutations(range(5)) if sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2 == 0]
Q = len(G)
assert Q == 60
idx = {p:i for i,p in enumerate(G)}
e = idx[tuple(range(5))]
M = np.array([[idx[tuple(p[q[i]] for i in range(5))] for q in G] for p in G], dtype=np.uint8)
I = np.array([int(np.where(M[i] == e)[0][0]) for i in range(Q)], dtype=np.uint8)
assert np.all(M[np.arange(Q), I] == e) and np.all(M[I, np.arange(Q)] == e)


def evaluate(w, H):
    z = np.asarray(w, dtype=np.uint8)
    h = np.asarray(H, dtype=np.int64)
    ans = np.full(len(h), e, dtype=np.uint8)
    for i in range(h.shape[1]):
        ans = M[ans, z[h[:,i]]]
    return ans


def make_host(n, r, m, simple, rng):
    if simple:
        supports = rng.sample(list(combinations(range(n), 2*r)), m)
        H = []
        for s in supports:
            h = list(s); rng.shuffle(h); H.append(tuple(h))
        assert len(set(map(frozenset,H))) == m
    else:
        H = [tuple(rng.sample(range(n), 2*r)) for _ in range(m)]
    assert all(len(set(h))==2*r for h in H)
    return np.array(H, dtype=np.int64)


def plan(n, r, H):
    chunks = list(permutations(range(n), r)); N=len(chunks)
    cidx = {c:i for i,c in enumerate(chunks)}
    L = np.array([cidx[tuple(h[:r])] for h in H], dtype=np.int64)
    R = np.array([cidx[tuple(h[r:])] for h in H], dtype=np.int64)
    adj = [[] for _ in range(2*N)]
    for j,(u,v) in enumerate(zip(L,R)):
        u=int(u); v=int(v)+N
        adj[u].append((v,j)); adj[v].append((u,j))
    seen={0}; todo=deque([0]); tree=[]
    while todo:
        u=todo.popleft()
        for v,j in adj[u]:
            if v not in seen:
                seen.add(v); todo.append(v); tree.append((u,v,j))
    if len(seen)!=2*N:
        return {'connected':False, 'reached':len(seen), 'nodes':2*N}
    # The common suffix excludes both distinguished indices.
    probes=[]
    for i in range(1,n):
        suffix=tuple(v for v in range(n) if v not in (0,i))[:r-1]
        assert len(suffix)==r-1
        probes.append((cidx[(i,)+suffix], cidx[(0,)+suffix]))
    return {'connected':True, 'N':N, 'tree':tree, 'L':L, 'R':R, 'probes':probes,
            'tree_rows':np.array([j for _,_,j in tree], dtype=np.int64)}


def decode(n, H, Y, p):
    if not p['connected']:
        return 'UNKNOWN', None, 0
    N=p['N']; vals=np.full(2*N,e,dtype=np.uint8)
    # P_left Q_right = Y, root P_0 = identity.
    for u,v,j in p['tree']:
        if u<N:
            vals[v]=M[I[vals[u]],Y[j]]
        else:
            vals[v]=M[Y[j],I[vals[u]]]
    assert np.array_equal(M[vals[p['L'][p['tree_rows']]], vals[N+p['R'][p['tree_rows']]]],Y[p['tree_rows']])
    ratios=np.array([e]+[int(M[vals[a],I[vals[b]]]) for a,b in p['probes']], dtype=np.uint8)
    candidates=[]
    for g in range(Q):
        w=M[ratios,g]
        if np.array_equal(evaluate(w,H[p['tree_rows']]),Y[p['tree_rows']]):
            candidates.append(w.copy())
    if not candidates:
        return 'NO',None,0
    # Every tree-compatible assignment has the same output on every possible
    # disjoint chunk edge, by the gauge lemma. Check that fact independently.
    pred=M[vals[p['L']],vals[N+p['R']]]
    for w in candidates:
        assert np.array_equal(evaluate(w,H),pred)
    if np.array_equal(pred,Y):
        w=candidates[0]
        assert np.array_equal(evaluate(w,H),Y)
        return 'YES',w,len(candidates)
    return 'NO',None,len(candidates)


def distinct_scope_check():
    n,k=6,4
    H=np.array(list(permutations(range(n),k)),dtype=np.int64)
    x,y=next((x,y) for x in range(Q) for y in range(Q) if M[x,y]!=M[y,x])
    probes=[]
    for i in range(n):
        z=np.full(n,e,dtype=np.uint8); z[i]=x; probes.append(z)
    for i,j in combinations(range(n),2):
        z=np.full(n,e,dtype=np.uint8); z[i]=x; z[j]=y; probes.append(z)
    table=np.array([evaluate(z,H) for z in probes],dtype=np.uint8).T
    count=len(set(map(bytes,table)))
    assert count==len(H)
    return {'n':n,'arity':k,'probes':len(probes),'ordered_scopes':len(H),'distinct_signatures':count}


def exhaustive_control():
    n,r=3,1
    H=np.array(list(permutations(range(n),2)),dtype=np.int64)
    p=plan(n,r,H); assert p['connected']
    seeds=np.array(list(product(range(Q),repeat=n)),dtype=np.uint8)
    images=M[seeds[:,H[:,0]],seeds[:,H[:,1]]]
    rng=np.random.default_rng(26001); records=[]
    for _ in range(6):
        planted=images[int(rng.integers(len(seeds)))].copy()
        arbitrary=rng.integers(Q,size=len(H),dtype=np.uint8)
        for kind,Y in [('planted',planted),('arbitrary',arbitrary)]:
            count=int(np.sum(np.all(images==Y,axis=1)))
            status,w,nb=decode(n,H,Y,p)
            assert (status=='YES') == (count>0)
            if count: assert nb==count
            records.append({'kind':kind,'true_count':count,'decoder':status,'tree_candidates':nb})
    return {'n':n,'arity':2,'assignments':len(seeds),'cases':records}


def dense_controls():
    rng=Random(261200); records=[]
    for n,r,m,simple in [(80,1,2500,True),(32,2,20000,True),(10,3,12000,False)]:
        for trial in range(3):
            H=make_host(n,r,m,simple,rng)
            p=plan(n,r,H)
            rec={'n':n,'arity':2*r,'m':m,'simple':simple,'trial':trial,'connected':p['connected']}
            if p['connected']:
                rec['tree_rows']=len(p['tree']); rec['chunk_nodes']=2*p['N']; rec['cases']=[]
                extra=next(j for j in range(m) if j not in set(p['tree_rows']))
                for _ in range(2):
                    W=[rng.randrange(Q) for _ in range(n)]
                    Y=evaluate(W,H)
                    status,w,c=decode(n,H,Y,p); assert status=='YES'
                    rec['cases'].append({'kind':'planted','result':status,'tree_candidates':c,'matches_planted':list(map(int,w))==W})
                    bad=Y.copy(); bad[extra]=(int(bad[extra])+1)%Q
                    status,w,c=decode(n,H,bad,p); assert status=='NO'
                    rec['cases'].append({'kind':'one_non_tree_symbol_corrupted','result':status,'tree_candidates':c})
            records.append(rec)
    return records


def sparse_split_controls():
    rng=Random(26004); records=[]
    for n in (16,24,32):
        m=n**3; r=4; N=math.perm(n,r)
        H=make_host(n,r,m,False,rng)
        L=[tuple(h[:r]) for h in H]; R=[tuple(h[r:]) for h in H]
        lc,rc=Counter(L),Counter(R)
        iso=sum(lc[u]==1 and rc[v]==1 for u,v in zip(L,R))
        records.append({'n':n,'arity':2*r,'m':m,'possible_chunks_per_side':N,
                        'isolated_edges':iso,'isolated_fraction':iso/m})
    return records


if __name__=='__main__':
    out={'distinct_scope_functions':distinct_scope_check(), 'exhaustive_control':exhaustive_control(),
         'dense_controls':dense_controls(), 'sparse_split_controls':sparse_split_controls()}
    path=Path(__file__).with_name('Kernel-R-increment-26-circuit-counting-and-chunk-results.json')
    path.write_text(json.dumps(out,indent=2)+'\n')
    print('distinct ordered scopes:',out['distinct_scope_functions'])
    print('exhaustive controls:',Counter(x['decoder'] for x in out['exhaustive_control']['cases']))
    for rec in out['dense_controls']:
        print('dense',rec['n'],rec['arity'],rec['trial'],rec['connected'],Counter(x['result'] for x in rec.get('cases',[])))
    for rec in out['sparse_split_controls']:
        print('sparse',rec)
