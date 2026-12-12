"""Reproducible arrays for the separation theorem, including a SAT reduction."""
from itertools import product
from random import Random
from collections import deque


def pair(i,y,z,p,q):
    """Emit the two ordinary clauses for (control = p) OR (y XOR z = q).

    Arguments i, y, z are distinct positive public variable IDs.
    """
    gate=i if p else -i
    last=z if q else -z
    return [(gate,y,last),(gate,-y,-last)]


def scramble(F,x,rng):
    vs=sorted({abs(v) for row in F for v in row})
    ids=list(range(1,len(vs)+1))
    rng.shuffle(ids)
    relabel={v:rng.choice((-1,1))*i for v,i in zip(vs,ids)}
    clauses=[tuple((1 if l>0 else -1)*relabel[abs(l)] for l in rng.sample(c,3))
             for c in F]
    rng.shuffle(clauses)
    word={abs(relabel[v]):b^int(relabel[v]<0) for v,b in x.items()}
    return clauses,word


def noisy(n,seed=12,latin="xor",holes=0,mode="random",relabel=True):
    """Include all active parity constraints and vary only the inactive labels."""
    if latin not in ("xor", "add") or mode not in ("random", "row-low", "column-low"):
        raise ValueError("unknown incidence or planting mode")
    if n < 2 or not 0 <= holes < n or (latin == "xor" and n == 2 and holes):
        raise ValueError("invalid order or number of holes")
    if n%2 or (latin=="xor" and (n & (n-1))):
        raise ValueError("use an even order, a power of two for XOR")
    rng=Random(seed)
    signs=[0]*(n//2)+[1]*(n//2)
    rng.shuffle(signs)
    x={i:rng.getrandbits(1) for i in range(1,3*n+1)}
    if mode=="row-low":
        x.update({i:0 for i in range(1,n+1)})
    if mode=="column-low":
        x.update({i+1:signs[i] for i in range(n)})
    rows=[]
    errors=0
    for j,k in product(range(n),repeat=2):
        i=(j^k) if latin=="xor" else (j+k)%n
        # For XOR orders >=4, multiplication by x modulo x^r+x+1
        # and its sum with the identity are both invertible.
        start=((j<<1)&(n-1))^(3 if j&(n//2) else 0)
        omitted=(k^start) if latin=="xor" else (j-k)%n
        if omitted<holes:
            continue
        a,b,c=i+1,n+1+j,2*n+1+k
        p=signs[j]
        active=x[a]!=p
        corrupt=(not active) and rng.getrandbits(1)
        errors+=int(corrupt)
        q=x[b]^x[c]^int(not active and not corrupt)
        rows.extend(pair(a,b,c,p,q))
    if relabel:
        rows,x=scramble(rows,x,rng)
    return rows,x,errors


def four_cycles(F):
    """One bipartite four-cycle per clause. Repeated control on opposite edges."""
    if not F or any(len(c)!=3 or len(set(map(abs,c)))!=3 or 0 in c for c in F):
        raise ValueError("nonempty E3-CNF on distinct variables required")
    vs=sorted({abs(l) for c in F for l in c})
    ids={v:i for i,v in enumerate(vs)}
    edges=[]
    for j,(a,b,c) in enumerate(F):
        # Base vertices are 4j+0 and 4j+2 on the left, 4j+1 and 4j+3 on the right.
        for u,v,lit,q in ((0,1,a,0),(2,1,b,0),(2,3,a,0),(0,3,c,1)):
            edges.append((ids[abs(lit)],4*j+u,4*j+v,int(lit>0),q))
    return vs,edges


def matching(remaining):
    """Find a perfect matching of a nonempty regular bipartite residual graph."""
    n=len(remaining)
    left=[-1]*n
    right=[-1]*n
    for source in range(n):
        queue=deque([source])
        parent={}
        end=None
        while queue and end is None:
            u=queue.popleft()
            for v in sorted(remaining[u]):
                if v in parent:
                    continue
                parent[v]=u
                if right[v]<0:
                    end=v
                    break
                queue.append(right[v])
        if end is None:
            raise ArithmeticError("no augmenting path")
        v=end
        while v!=-1:
            u=parent[v]
            left[u],right[v],v=v,u,left[u]
    for u,v in enumerate(left):
        remaining[u].remove(v)
    return left


def reduce_sat(F,t):
    """Full Latin array. Parameter t controls the amount of separation."""
    if type(t)!=int or t<1:
        raise ValueError("use a positive integer t")
    vs,edges=four_cycles(F)
    p=len(vs)
    size=4*len(F)
    L=p+2*t
    n=size*2*L
    def ix(v,g,h):
        return (2*v+g)*L+(h%L)
    remaining=[set(range(n)) for i in range(n)]
    clauses=[]
    def add(i,perm,disabled,parity):
        assert len(set(perm))==n
        for a,b in enumerate(perm):
            remaining[a].remove(b)
            clauses.extend(pair(1+i,n+1+a,2*n+1+b,disabled[a],parity[a]))
    coords=list(product(range(size),range(2),range(L)))
    for i in range(p):
        perm=[ix(v,g,h+i) for v,g,h in coords]
        disabled=[0]*n
        parity=[0]*n
        for gate,u,v,bit,q in edges:
            if gate!=i:
                continue
            left,right=ix(u,0,0),ix(v,0,-i)
            perm[left],perm[right]=perm[right],perm[left]
            for a in (left,right):
                disabled[a]=bit
                parity[a]=q
        add(i,perm,disabled,parity)
    control=p
    for a,b in product(range(2),repeat=2):
        for r in range(t):
            shift=p+a*t+r
            perm=[ix(v,g^a^b,h+shift) for v,g,h in coords]
            disabled=[int(g==a) for v,g,h in coords]
            add(control,perm,disabled,[0]*n)
            control+=1
    while control<n:
        perm=matching(remaining)
        for a,b in enumerate(perm):
            clauses.extend(pair(control+1,n+1+a,2*n+1+b,0,0))
        control+=1
    assert len(clauses)==2*n*n and all(not row for row in remaining)
    return clauses,dict(n=n,L=L,variables=vs,edges=edges,vertices=size)


def extend_base(info,assignment):
    """Complete an input assignment, or return None for an unsatisfied clause."""
    n,L,vs=info["n"],info["L"],info["variables"]
    x={i+1:assignment[v] for i,v in enumerate(vs)}
    x.update({i:0 for i in range(len(vs)+1,n+1)})
    graph=[[] for _ in range(info["vertices"])]
    for i,a,b,p,q in info["edges"]:
        if x[i+1]!=p:
            graph[a].append((b,q))
            graph[b].append((a,q))
    labels={}
    for root in range(len(graph)):
        if root in labels:
            continue
        labels[root]=0
        stack=[root]
        while stack:
            a=stack.pop()
            for b,q in graph[a]:
                v=labels[a]^q
                if b in labels and labels[b]!=v:
                    return None
                if b not in labels:
                    labels[b]=v
                    stack.append(b)
    for i in range(n):
        x[n+1+i]=x[2*n+1+i]=labels[i//(2*L)]
    return x
