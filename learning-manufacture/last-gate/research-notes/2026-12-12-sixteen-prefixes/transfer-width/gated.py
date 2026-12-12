"""Exact search for a separated system of conditional parity equations.

Python 3.10+. Variable IDs in the input are signed, nonzero integers.
Internally the controls use indices 0..n-1, and the two endpoint classes
have distinct joint indices 0..n-1 and n..2n-1, in their own namespace.
"""
from collections import defaultdict, Counter
from itertools import product, combinations


class OutsideFamily(ValueError):
    """The input does not match the automatic recognition interface."""


class Parities:
    def __init__(self,n):
        self.parent=list(range(n))
        self.size=[1]*n
        self.delta=[0]*n
        self.count=n

    def copy(self):
        other=object.__new__(Parities)
        other.parent=self.parent.copy()
        other.size=self.size.copy()
        other.delta=self.delta.copy()
        other.count=self.count
        return other

    def find(self,u):
        p=0
        while u!=self.parent[u]:
            p^=self.delta[u]
            u=self.parent[u]
        return u,p

    def join(self,u,v,q):
        a,b=self.find(u)
        c,d=self.find(v)
        if a==c:
            return b^d==q
        if self.size[a]<self.size[c]:
            a,c=c,a
        self.parent[c]=a
        self.delta[c]=q^b^d
        self.size[a]+=self.size[c]
        self.count-=1
        return True


def binary(clauses,variables):
    """Return a satisfying assignment of a binary formula or None."""
    adj=defaultdict(list)
    rev=defaultdict(list)
    nodes=[s*v for v in variables for s in (-1,1)]
    for a,b in clauses:
        for i,j in ((-a,b),(-b,a)):
            adj[i].append(j)
            rev[j].append(i)
    order=[]
    seen=set()
    for v in nodes:
        if v in seen:
            continue
        stack=[(v,False)]
        while stack:
            a,exit_=stack.pop()
            if exit_:
                order.append(a)
            elif a not in seen:
                seen.add(a)
                stack.append((a,True))
                stack.extend((j,False) for j in adj[a] if j not in seen)
    comps={}
    for i,a in enumerate(reversed(order)):
        if a in comps:
            continue
        stack=[a]
        while stack:
            v=stack.pop()
            if v not in comps:
                comps[v]=i
                stack.extend(rev[v])
    if any(comps[v]==comps[-v] for v in variables):
        return None
    return {v:int(comps[v]>comps[-v]) for v in variables}


def valid(formula,x):
    return all(any(x[abs(l)]==int(l>0) for l in c) for c in formula)


class Array:
    def __init__(self,formula):
        self.formula=list(map(tuple,formula))
        groups=defaultdict(set)
        for c in self.formula:
            if len(c)!=3 or len(set(map(abs,c)))!=3 or any(type(l)!=int or not l for l in c):
                raise OutsideFamily("use signed triples on distinct variables")
            key=tuple(sorted(map(abs,c)))
            groups[key].add(tuple(sorted(c,key=abs)))
        controls=set()
        graph=defaultdict(set)
        edges=[]
        for key,pair in groups.items():
            if len(pair)!=2:
                raise OutsideFamily("need two distinct clauses on each scope")
            c,d=sorted(pair)
            common=set(c)&set(d)
            if len(common)!=1:
                raise OutsideFamily("a pair must have exactly one common signed literal")
            gate=next(iter(common))
            a,b=[v for v in c if v!=gate]
            x,y,z=abs(gate),abs(a),abs(b)
            controls.add(x)
            graph[y].add(z)
            graph[z].add(y)
            edges.append((x,y,z,int(gate>0),1^int(a<0)^int(b<0)))
        if not graph or set(graph)&controls:
            raise OutsideFamily("controls and endpoints must be disjoint")
        root=min(graph)
        side={root:0}
        stack=[root]
        while stack:
            y=stack.pop()
            for z in graph[y]:
                if z not in side:
                    side[z]=1-side[y]
                    stack.append(z)
                if side[z]==side[y]:
                    raise OutsideFamily("endpoint incidence is not bipartite")
        if len(side)!=len(graph):
            raise OutsideFamily("automatic recognition requires connected endpoints")
        self.x=sorted(controls)
        self.n=n=len(controls)
        yids=sorted(v for v in side if not side[v])
        zids=sorted(v for v in side if side[v])
        if len(yids)!=n or len(zids)!=n:
            raise OutsideFamily("three equally sized classes required")
        self.nodes=yids+zids
        ix={v:i for i,v in enumerate(self.x)}
        iv={v:i for i,v in enumerate(self.nodes)}
        self.rows=[]
        self.by_gate=[[] for _ in self.x]
        self.around=[{} for _ in self.nodes]
        self.parts=(range(n),range(n,2*n))
        pairs=set()
        for x,y,z,p,q in sorted(edges):
            i=ix[x]
            a,b=sorted([iv[y],iv[z]])
            if (a,b) in pairs or i in self.around[a] or i in self.around[b]:
                raise OutsideFamily("each pair has at most one control, each control a matching")
            pairs.add((a,b))
            self.rows.append((i,a,b,p,q))
            self.by_gate[i].append((a,b,p,q))
            self.around[a][i]=(b,p,q)
            self.around[b][i]=(a,p,q)
        masks=[(sum(1<<i for i in adj),sum(p<<i for i,(_,p,_) in adj.items()))
               for adj in self.around]
        self.distance=min(((u^v)&s&t).bit_count() for s,u in masks[:n] for t,v in masks[n:])
        self.separated=4*self.distance>=n

    def with_gate(self,uf,i,value):
        out=uf.copy()
        for a,b,p,q in self.by_gate[i]:
            if p!=value and not out.join(a,b,q):
                return None
        return out

    def fix_side(self,uf,which,pins,stats,limit=5):
        """Return (exhausted, solution). Guess relative-component orientations."""
        n=self.n
        part=self.parts[which]
        ids={a:uf.find(a) for a in part}
        roots=sorted({r for r,t in ids.values()})
        if len(roots)>limit:
            return False,None
        stats["side_calls"]+=1
        for word in product((0,1),repeat=len(roots)):
            bits=dict(zip(roots,word))
            fixed={a:bits[r]^t for a,(r,t) in ids.items()}
            cnf=[]
            for i,a,b,p,q in self.rows:
                if which:
                    a,b=b,a
                cnf.append((self.x[i] if p else -self.x[i],
                            self.nodes[b] if fixed[a]^q else -self.nodes[b]))
            for i,t in pins.items():
                lit=self.x[i] if t else -self.x[i]
                cnf.append((lit,lit))
            stats["binary_calls"]+=1
            rest=binary(cnf,self.x+[self.nodes[b] for b in self.parts[1-which]])
            if rest is not None:
                sol={**rest,**{self.nodes[a]:t for a,t in fixed.items()}}
                if not valid(self.formula,sol):
                    raise ArithmeticError("binary completion failed")
                return True,sol
        return True,None

    def low(self,stats):
        """Guess the index of a low-degree vertex, never its hidden label."""
        n=self.n
        for u,adj in enumerate(self.around):
            stats["low_centers"]+=1
            other=int(u<n)
            predicted={}
            for v in self.parts[other]:
                nb={}
                for i,(w,p,q) in self.around[v].items():
                    if i in adj and adj[i][1]!=p:
                        nb[w]=q
                predicted[v]=nb
            uf=Parities(2*n)
            ok=True
            for v,w in combinations(self.parts[other],2):
                v0,v1=predicted[v],predicted[w]
                joint=v0.keys()&v1.keys()
                if 32*len(joint)<=n:
                    continue
                votes=sum(v0[l]^v1[l] for l in joint)
                if 2*votes==len(joint) or not uf.join(v,w,int(2*votes>len(joint))):
                    ok=False
                    break
            if ok:
                _,sol=self.fix_side(uf,other,{},stats)
                if sol is not None:
                    return sol
        return None

    def quick(self,stats,budget=None):
        """Polynomially capped search. A closed tree is an exact decision."""
        n=self.n
        if budget is None:
            budget=4*n+16
        stack=[(Parities(2*n),{})]
        while stack:
            if stats["quick_nodes"]>=budget:
                return False,None
            stats["quick_nodes"]+=1
            uf,pins=stack.pop()
            closed,sol=self.fix_side(uf,0,pins,stats)
            if not closed:
                closed,sol=self.fix_side(uf,1,pins,stats)
            if sol is not None:
                return True,sol
            if closed:
                continue
            best=None
            for i in range(n):
                if i in pins:
                    continue
                choices=[]
                for b in (0,1):
                    alt=self.with_gate(uf,i,b)
                    if alt is not None:
                        choices.append((alt,b))
                if len(choices)<2:
                    best=(None,i,choices)
                    break
                score=max(a.count for a,b in choices)
                if best is None or score<best[0]:
                    best=score,i,choices
            if best is None:
                return True,self.read_components(uf,pins)
            _,i,choices=best
            for alt,b in sorted(choices,key=lambda p:-p[0].count):
                if alt.count==uf.count and len(choices)==2 and all(
                        f.count==uf.count for f,_ in choices) and b==1:
                    # Both values already hold throughout the current parity space.
                    continue
                stack.append((alt,{**pins,i:b}))
        return True,None

    def read_components(self,uf,pins):
        sol={self.x[i]:b for i,b in pins.items()}
        sol.update({self.nodes[a]:uf.find(a)[1] for a in range(2*self.n)})
        if not valid(self.formula,sol):
            raise ArithmeticError("inconsistent completed parity components")
        return sol

    def finish(self,uf,pins,stats):
        """Complete a sampled graph on the branch with high active degrees."""
        n=self.n
        classes=defaultdict(list)
        for u in range(2*n):
            r,t=uf.find(u)
            classes[r].append((u,t))
        large=[c for c in classes.values() if 512*len(c)>n]
        if 512*(2*n-sum(map(len,large)))>n:
            return None
        stats["large_components"]=len(large)
        for orientation in product((0,1),repeat=len(large)):
            fixed={u:a^t for a,c in zip(orientation,large) for u,t in c}
            sol=self.complete_large(fixed,pins,stats)
            if sol is not None:
                return sol
        return None

    def complete_large(self,fixed,pins,stats):
        """The two-way branches each pin at least n/256 fresh controls."""
        n=self.n
        def extend(values,controls):
            controls=controls.copy()
            for i,a,b,p,q in self.rows:
                if a in values and b in values and values[a]^values[b]!=q:
                    if controls.setdefault(i,p)!=p:
                        return None
            return controls

        controls=extend(fixed,pins)
        if controls is None:
            return None
        stack=[(fixed,controls)]
        while stack:
            vals,ctrl=stack.pop()
            stats["tail_nodes"]+=1
            if len(vals)==2*n:
                sol={self.x[i]:ctrl.get(i,0) for i in range(n)}
                sol.update({self.nodes[u]:t for u,t in vals.items()})
                if valid(self.formula,sol):
                    return sol
                continue
            u=next(i for i in range(2*n) if i not in vals)
            forced=set()
            votes=Counter()
            for i,(v,p,q) in self.around[u].items():
                if v not in vals:
                    continue
                recommendation=vals[v]^q
                if i not in ctrl:
                    votes[recommendation]+=1
                elif ctrl[i]!=p:
                    forced.add(recommendation)
            if len(forced)>1:
                continue
            options=forced or [t for t in (0,1) if 256*votes[t]>=n]
            for t in options:
                more={**vals,u:t}
                next_ctrl=extend(more,ctrl)
                if next_ctrl is not None:
                    if len(options)==2:
                        assert 256*(len(next_ctrl)-len(ctrl))>=n
                    stack.append((more,next_ctrl))
        return None

    def dense(self,stats):
        from sampler import shifts
        n=self.n
        matchings=[[(a,b-n) for a,b,p,q in group] for group in self.by_gate]
        for sample in shifts(matchings):
            stats["samples"]+=1
            stack=[(0,Parities(2*n),{})]
            while stack:
                pos,uf,pins=stack.pop()
                stats["sample_nodes"]+=1
                closed,sol=self.fix_side(uf,0,pins,stats)
                if not closed:
                    closed,sol=self.fix_side(uf,1,pins,stats)
                if sol is not None:
                    return sol
                if closed:
                    continue
                if pos==len(sample):
                    if pos==n:
                        return self.read_components(uf,pins)
                    sol=self.finish(uf,pins,stats)
                    if sol is not None:
                        return sol
                    continue
                i=sample[pos]
                for b in (0,1):
                    alt=self.with_gate(uf,i,b)
                    if alt is not None:
                        stack.append((pos+1,alt,{**pins,i:b}))
        return None


def solve(formula,quick_only=False,budget=None):
    """Return SAT/UNSAT on the recognized class, or ABSTAIN outside it."""
    try:
        a=Array(formula)
    except OutsideFamily as exc:
        return dict(status="ABSTAIN",reason=str(exc),assignment=None)
    stats=Counter()
    def report(method,sol,exact=True):
        if sol is not None and not valid(a.formula,sol):
            raise ArithmeticError("witness verification failed")
        status="SAT" if sol is not None else ("UNSAT" if exact else "ABSTAIN")
        return dict(status=status,method=method,assignment=sol,n=a.n,
                    distance=a.distance,separated=a.separated,counts=dict(stats))
    exhausted,sol=a.quick(stats,budget)
    if exhausted:
        return report("component search",sol)
    if not a.separated:
        return report("outside separation promise",None,False)
    sol=a.low(stats)
    if sol is not None:
        return report("low degree",sol)
    if quick_only:
        return report("capped search",None,False)
    return report("dense completion",a.dense(stats))


if __name__=="__main__":
    import json,sys
    data=json.load(sys.stdin)
    clauses=data["clauses"] if isinstance(data,dict) else data
    print(json.dumps(solve(clauses,quick_only="--quick" in sys.argv),indent=2))
