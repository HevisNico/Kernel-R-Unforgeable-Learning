"""Exact F4 checks for increment 20. Requires numpy, no external solver.
Tests a restricted decoder with supplied local baselines, not general inversion.
"""
from itertools import product
from collections import Counter, deque
from random import Random
import json, argparse
import numpy as np

M=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint8)
INV=(0,1,3,2); I=(1,0,0,1)
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def mul(a,b): return tuple(int(M[a[2*i],b[j]]^M[a[2*i+1],b[2+j]]) for i in range(2) for j in range(2))
def adj(a): return (a[3],a[1],a[2],a[0])
def det(a): return int(M[a[0],a[3]]^M[a[1],a[2]])
def tr(a): return a[0]^a[3]
def p3(a,b,c): return mul(mul(a,b),c)
G=[a for a in product(range(4),repeat=4) if det(a)==1]; gi={a:i for i,a in enumerate(G)}
T=[g for g in G if tr(g)==0]; assert len(G)==60 and len(T)==16
E=[tuple(int(i==j) for i in range(4)) for j in range(4)]
gm=[[gi[mul(a,b)] for b in G] for a in G]; iv=[gi[adj(a)] for a in G]; e=gi[I]; ti={gi[g] for g in T}
moves=[(a,b,iv[gm[a][b]]) for a in ti for b in ti if gm[a][b] in ti]; assert len(moves)==76

def local_checks():
    count=0
    for a,b,c in product(T,repeat=3):
        p=p3(a,b,c)==I; l=add(add(a,b),c)==I; assert p==l; count+=p
    assert count==76
    d={(e,e):0}; todo=deque(d)
    while todo:
        a,b=todo.popleft(); ab=gm[a][b]; c=iv[ab]
        for h,k,l in moves:
            x=gm[h][a]; y=gm[iv[a]][gm[k][ab]]; z=iv[gm[x][y]]
            assert gm[z][iv[c]] in ti
            if (x,y) not in d: d[x,y]=d[a,b]+1; todo.append((x,y))
    hist=dict(sorted(Counter(d.values()).items())); assert hist=={0:1,1:75,2:2352,3:1172}
    sizes=Counter()
    for g in G:
        if g==I: continue
        size=sum(tr(mul(h,adj(g)))==0 for h in T)
        order=2 if mul(g,g)==I else 3 if p3(g,g,g)==I else 5
        assert size=={2:4,3:3,5:5}[order]; sizes[order,size]+=1
    return {'trace_zero_triples':len(T)**3,'satisfying_triples':count,'distances':hist,'two_copy_intersections':{f'{p}:{s}':v for (p,s),v in sorted(sizes.items())}}

def host(n,rng):
    while True:
        slots=list(range(n))*4; rng.shuffle(slots); H=[tuple(slots[i:i+3]) for i in range(0,len(slots),3)]
        if all(len(set(j))==3 for j in H) and len({frozenset(j) for j in H})==len(H): return H

def compatible_model(H,W,rng):
    B=[]
    for a,b,c in H:
        x,y,z=W[a],W[b],W[c]; xy=mul(x,y); h,k,l=(G[i] for i in rng.choice(moves))
        B.append((mul(h,x),mul(p3(adj(x),k,x),y),mul(p3(adj(xy),l,xy),z)))
        assert p3(*B[-1])==p3(x,y,z)
        assert all(tr(mul(v,adj(w)))==0 for v,w in zip((x,y,z),B[-1]))
    return B

def random_model(Y,rng):
    B=[]
    for target in Y:
        a,b=rng.choice(G),rng.choice(G); B.append((a,b,mul(adj(mul(a,b)),target)))
    return B

def closure(n,H,S):
    marks=set(S); C=set(); inc=[[] for _ in range(n)]
    for j,line in enumerate(H):
        for v in line: inc[v].append(j)
    while True:
        v=next((v for v in range(n) if v not in C and sum(j in marks for j in inc[v])>=2),None)
        if v is None: return C
        C.add(v); marks.update(inc[v])

def peel(H,Y,n,fixed):
    W=list(fixed)
    while True:
        progress=False
        for (a,b,c),y in zip(H,Y):
            A,B,C=W[a],W[b],W[c]
            if sum(x is None for x in (A,B,C))!=1: continue
            if A is None: W[a]=p3(y,adj(C),adj(B))
            elif B is None: W[b]=p3(adj(A),y,adj(C))
            else: W[c]=p3(adj(B),adj(A),y)
            progress=True
        if not progress: break
    if any(w is None for w in W): return None
    if not all(p3(W[a],W[b],W[c])==y for (a,b,c),y in zip(H,Y)): return False
    return W

def rref(A,cols):
    A=A.copy(); r=0; piv=[]
    for j in range(cols):
        nz=np.flatnonzero(A[r:,j])
        if not len(nz): continue
        i=r+int(nz[0]); A[[r,i]]=A[[i,r]]; A[r]=M[INV[int(A[r,j])],A[r]]
        ix=np.flatnonzero(A[:,j]); ix=ix[ix!=r]
        if len(ix): A[ix]^=M[A[ix,j,None],A[r,None,:]]
        piv.append(j); r+=1
        if r==len(A): break
    return A,piv

def solve(A):
    A,piv=rref(A,A.shape[1]-1); r=len(piv); N=A.shape[1]-1
    if np.any(A[r:,-1]): return None,None
    P=set(piv); f=[j for j in range(N) if j not in P]
    x=np.zeros(N,dtype=np.uint8); x[piv]=A[:r,-1]
    K=np.zeros((len(f),N),dtype=np.uint8)
    if f:
        K[np.arange(len(f)),f]=1; K[:,piv]=A[:r,f].T
    return x,K

def linear_system(H,Y,B,S,n):
    rows=np.zeros((7*(len(H)-len(S)),4*n+1),dtype=np.uint8); at=0
    for j,(a,b,c) in enumerate(H):
        if j in S: continue
        x,y,z=B[j]; target=Y[j]; assert p3(x,y,z)==target
        for k,basis in enumerate(E):
            rows[at:at+4,4*a+k]=mul(basis,mul(y,z))
            rows[at:at+4,4*b+k]=p3(x,basis,z)
            rows[at:at+4,4*c+k]=mul(mul(x,y),basis)
        rows[at:at+4,-1]=target
        for i,(v,g) in enumerate(zip((a,b,c),(x,y,z))): rows[at+4+i,4*v:4*v+4]=[tr(mul(basis,adj(g))) for basis in E]
        at+=7
    return rows

def decode(H,Y,B,S,n,cap=8):
    C=closure(n,H,S); A=linear_system(H,Y,B,S,n); x,K=solve(A)
    out={'erased_lines':len(S),'closure':len(C)}
    if x is None: return dict(out,status='NO_WITHIN_RESTRICTION',rank_rejection=True),None
    ext=[v for v in range(n) if v not in C]; ix=[4*v+k for v in ext for k in range(4)]
    xp=x[ix]; Kp,piv=rref(K[:,ix],len(ix)); Kp=Kp[:len(piv)]; out.update(nullity=len(K),exterior_nullity=len(Kp))
    if len(Kp)>cap: return dict(out,status='UNKNOWN_LARGE_PROJECTION'),None
    known=set(ext)
    while True:
        old=len(known)
        for line in H:
            missing=set(line)-known
            if len(missing)==1: known.update(missing)
        if len(known)==old: break
    if len(known)!=n: return dict(out,status='UNKNOWN_NONPEELABLE'),None
    sols=[]
    for coefs in product(range(4),repeat=len(Kp)):
        z=xp.copy()
        for coef,k in zip(coefs,Kp): z^=M[coef,k]
        fixed=[None]*n
        for i,v in enumerate(ext): fixed[v]=tuple(int(t) for t in z[4*i:4*i+4])
        if not all(det(fixed[v])==1 for v in ext): continue
        W=peel(H,Y,n,fixed)
        if W is None: return dict(out,status='UNKNOWN_NONPEELABLE'),None
        if W is False: continue
        if all(tr(mul(W[v],adj(g)))==0 for j,line in enumerate(H) if j not in S for v,g in zip(line,B[j])): sols.append(W)
    return dict(out,status='YES' if sols else 'NO_WITHIN_RESTRICTION',verified_count=len(sols)),sols[0] if sols else None

def benchmark():
    data=[]
    for n in (30,60,120,300):
        rng=Random(2020+n)
        for trial in range(4):
            H=host(n,rng); W=[rng.choice(G) for _ in range(n)]; Y=[p3(W[a],W[b],W[c]) for a,b,c in H]
            B=compatible_model(H,W,rng); res,z=decode(H,Y,B,set(),n)
            assert z is not None and res['status']=='YES' and all(p3(z[a],z[b],z[c])==y for (a,b,c),y in zip(H,Y))
            data.append(dict(n=n,trial=trial,scheme='compatible',recovered_planted=z==W,**res))
            Br=random_model(Y,rng); res,z=decode(H,Y,Br,set(),n)
            data.append(dict(n=n,trial=trial,scheme='independent_public',recovered_planted=z==W,**res))
    n=300; rng=Random(2042); H=host(n,rng); W=[rng.choice(G) for _ in range(n)]; Y=[p3(W[a],W[b],W[c]) for a,b,c in H]
    B=compatible_model(H,W,rng); centers=[]; used=set()
    for v in range(n):
        star={j for j,line in enumerate(H) if v in line}; vertices={w for j in star for w in H[j]}
        if vertices&used: continue
        centers.append(v); used.update(vertices)
        if len(centers)==8: break
    for count in (1,2,4,8):
        S={j for j,line in enumerate(H) if set(line)&set(centers[:count])}; B2=list(B)
        for j in S: B2[j]=random_model([Y[j]],rng)[0]
        res,z=decode(H,Y,B2,S,n); data.append(dict(n=n,scheme='known_erasure',centers=count,recovered_planted=z==W,**res))
        if res['status']=='YES': assert z==W
    return data

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--out',default='Kernel-R-increment-20-involution-consensus-results.json'); args=ap.parse_args()
    out={'local':local_checks(),'runs':benchmark()}
    with open(args.out,'w') as f: json.dump(out,f,indent=2)
    print('local',out['local']); print(Counter((r['scheme'],r['status']) for r in out['runs']))
    print('compatible nullities',Counter(r.get('nullity') for r in out['runs'] if r['scheme']=='compatible'))
    for r in out['runs']:
        if r['scheme']=='known_erasure': print(r)
