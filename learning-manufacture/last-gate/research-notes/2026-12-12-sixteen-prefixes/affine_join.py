"""Composition across affine directions in binary exact-one graphs.

Python >=3.10, standard library only. Run without options for checks and
examples. Run --json to screen marked graphs on stdin. The predictor is
partial. A surviving value is never reported as a verified solution.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
import argparse
import json
import random
import sys


class Conflict(Exception):
    """The current relaxation has no Boolean point."""


def indices(a):
    while a:
        b=a & -a
        yield b.bit_length()-1
        a^=b


def contract(rows):
    """A signed literal 2*i+s is x_i XOR s. Collapse complementary pairs."""
    order=sorted({u for r in rows for u in r})
    adj={u:[] for u in order}
    if not all(1<=len(r)<=3 and len(set(r))==len(r) for r in rows):
        raise ValueError('Rows must have one to three distinct entries')
    for r in rows:
        if len(r)==2:
            a,b=r
            adj[a].append(b)
            adj[b].append(a)
    label={}
    n=0
    for v in order:
        if v in label:
            continue
        label[v]=2*n
        n+=1
        q=[v]
        for u in q:
            for w in adj[u]:
                if w not in label:
                    label[w]=label[u]^1
                    q.append(w)
                elif label[w]==label[u]:
                    raise Conflict('odd cycle of complements')
    core=sorted({tuple(sorted(label[v] for v in r)) for r in rows if len(r)!=2})
    return n,core,label


# In a field row, bit 0 is the constant and bit i+1 is x_i.
# Two disjoint integers encode coefficients +1 and -1, respectively.
Z=(0,0)
ONE=(1,0)


def plus(a,b,p):
    x,y=a
    u,v=b
    if p==2:
        return x^u,0
    return (x&~(u|v))|(u&~(x|y))|(y&v),(y&~(u|v))|(v&~(x|y))|(x&u)


def neg(a,p):
    return a if p==2 else (a[1],a[0])


def literal(l,p):
    x=1<<((l>>1)+1)
    if not l&1:
        return x,0
    return (x|1,0) if p==2 else (1,x)


class Space:
    """Immutable old echelon rows, append-only updates. Equations equal zero."""
    def __init__(self,n,p):
        self.n=n
        self.p=p
        self.B={}

    def fork(self):
        r=Space(self.n,self.p)
        r.B=self.B.copy()
        return r

    def add(self,r):
        while r!=Z:
            a,b=r
            k=(a|b).bit_length()-1
            if k==0:
                raise Conflict('constant row modulo '+str(self.p))
            if b>>k:
                r=b,a
            pivot=self.B.get(k)
            if pivot is None:
                self.B[k]=r
                return True
            r=plus(r,neg(pivot,self.p),self.p)
        return False

    def row(self,ls):
        r=neg(ONE,self.p)
        for l in ls:
            r=plus(r,literal(l,self.p),self.p)
        self.add(r)

    def equate(self,l,m):
        self.add(plus(literal(l,self.p),neg(literal(m,self.p),self.p),self.p))

    def forms(self):
        """Expressions in the unpivoted columns, retaining the constant bit."""
        p=self.p
        ans=[ONE]
        for k in range(1,self.n+1):
            if k not in self.B:
                ans.append((1<<k,0))
            else:
                a,b=self.B[k]
                t=Z
                for j in indices(a^(1<<k)):
                    t=plus(t,neg(ans[j],p),p)
                for j in indices(b):
                    t=plus(t,ans[j],p)
                ans.append(t)
        return ans[1:]

    def consequences(self):
        """All pins and signed equalities from proportional directions."""
        groups=defaultdict(list)
        force=[]
        eq=[]
        p=self.p
        for i,(a,b) in enumerate(self.forms()):
            c=((a&1)-(b&1))%p
            a&=~1
            b&=~1
            if not a|b:
                if c==2:
                    raise Conflict('constant outside Boolean domain')
                force.append(2*i+1-c)
            else:
                s=1
                if b>a:
                    a,b=b,a
                    s=-1
                groups[(a,b)].append((i,s,c))
        for g in groups.values():
            if len(g)==1:
                continue
            allowed={0,1} if p==2 else {0,1,2}-{((2-c)*s)%3 for i,s,c in g}
            if not allowed:
                raise Conflict('all ternary values excluded')
            t=min(allowed)
            i,s,c=g[0]
            ref=(c+s*t)%p
            for j,h,d in g:
                bit=(d+h*t)%p
                if len(allowed)==1:
                    force.append(2*j+1-bit)
                elif i!=j:
                    eq.append((2*i,2*j+(bit^ref)))
        return force,eq


def common_rows(parent,left,right):
    """Basis modulo parent of the intersection of child equation spaces.

    Reduce right-only rows in a tagged basis. The tag is the contribution
    from the left space. A zero residual yields an equation valid in both.
    """
    if left is None and right is None:
        raise Conflict('both sides refuted')
    if left is None or right is None:
        other=right if left is None else left
        yield from (a for k,a in other.B.items() if k not in parent.B)
        return
    if len(left.B)==len(parent.B) or len(right.B)==len(parent.B):
        return
    p=parent.p
    # Common parent rows can carry zero tag. They already belong to both.
    new={}
    for i,r in right.B.items():
        if i in parent.B:
            continue
        tag=Z
        while r!=Z:
            a,b=r
            k=(a|b).bit_length()-1
            if b>>k:
                r=b,a
                tag=neg(tag,p)
            if k in left.B:
                q=left.B[k]
                t=Z if k in parent.B else q
            elif k in new:
                q,t=new[k]
            else:
                new[k]=(r,tag)
                break
            r=plus(r,neg(q,p),p)
            tag=plus(tag,neg(t,p),p)
        else:
            if tag!=Z:
                yield tag


def implication_closure(n,edges,forced,eq):
    """SCCs and reachability in the condensation DAG, including contrapositives."""
    adj=[[] for _ in range(2*n)]
    rev=[[] for _ in range(2*n)]
    def arrow(i,j):
        adj[i].append(j)
        rev[j].append(i)
    for i,j in edges:
        arrow(i,j)
    for i in forced:
        arrow(i^1,i)
    for i,j in eq:
        arrow(i,j)
        arrow(j,i)
        arrow(i^1,j^1)
        arrow(j^1,i^1)
    order=[]
    seen=set()
    for i in range(2*n):
        if i in seen:
            continue
        stack=[i]
        while stack:
            a=stack.pop()
            if a<0:
                order.append(~a)
            elif a not in seen:
                seen.add(a)
                stack.append(~a)
                stack.extend(adj[a])
    comp=[-1]*(2*n)
    blocks=[]
    for i in reversed(order):
        if comp[i]!=-1:
            continue
        k=len(blocks)
        comp[i]=k
        q=[i]
        for j in q:
            for a in rev[j]:
                if comp[a]==-1:
                    comp[a]=k
                    q.append(a)
        blocks.append(q)
    reach=[1<<i for i in range(len(blocks))]
    for k in reversed(range(len(blocks))):
        for i in blocks[k]:
            for j in adj[i]:
                reach[k]|=reach[comp[j]]
    newforce=[]
    neweq=[]
    reps={}
    for i in range(0,2*n,2):
        a,b=comp[i],comp[i+1]
        if a==b:
            raise Conflict('literal and complement in the same SCC')
        if (reach[a]>>b)&1:
            newforce.append(i^1)
        elif (reach[b]>>a)&1:
            newforce.append(i)
        elif a in reps:
            neweq.append((i,reps[a]))
        else:
            reps[a]=i
            reps[b]=i^1
    return newforce,neweq,comp,reach


def fork(state):
    return tuple(s.fork() for s in state)


def rank(state):
    return sum(len(s.B) for s in state)


def assert_lit(state,l):
    for s in state:
        s.row((l,))


class Network:
    def __init__(self,rows):
        self.n,self.core,self.labels=contract(rows)
        self.edges=set()
        self.freq=Counter()
        self.stats=Counter()
        self.initial=(Space(self.n,2),Space(self.n,3))
        for r in self.core:
            for s in self.initial:
                s.row(r)
            for i,j in combinations(r,2):
                self.edges.add((i,j^1))
                self.edges.add((j,i^1))
            self.freq.update(l>>1 for l in r)

    def start(self,pins):
        state=fork(self.initial)
        for v,b in pins.items():
            if b not in (0,1):
                raise ValueError('invalid bit')
            assert_lit(state,self.labels[v]^(b^1))
        return state

    def close(self,state):
        while True:
            self.stats['base_rounds']+=1
            old=rank(state)
            eq=[]
            fixed=[]
            for s in state:
                a,b=s.consequences()
                fixed+=a
                eq+=b
            f,e,comp,reach=implication_closure(self.n,self.edges,fixed,eq)
            for l in f:
                assert_lit(state,l)
            for i,j in e:
                for s in state:
                    s.equate(i,j)
            if rank(state)==old:
                return f,comp,reach

    def infer(self,state,depth=0,cap=None):
        """Iterate all coordinate splits at each depth. cap limits work per
        round, only for optional fast screening. An unsuccessful proof abstains.
        """
        try:
            while True:
                forced,comp,reach=self.close(state)
                if depth==0:
                    return state
                taken={i>>1 for i in forced}
                groups=set()
                pivots=[]
                for v in sorted(range(self.n),key=lambda i:(-self.freq[i],i)):
                    pair=min(comp[2*v],comp[2*v+1])
                    if v not in taken and pair not in groups:
                        groups.add(pair)
                        pivots.append(v)
                old=rank(state)
                accum=fork(state)
                for v in pivots[:cap]:
                    self.stats['splits']+=1
                    outcomes=[]
                    for b in (0,1):
                        child=fork(state)
                        try:
                            assert_lit(child,2*v+(b^1))
                            outcomes.append(self.infer(child,depth-1,cap))
                        except Conflict:
                            outcomes.append(None)
                    if None in outcomes:
                        self.stats['side_refutations']+=outcomes.count(None)
                    for i,p in enumerate((2,3)):
                        lhs,rhs=(None if r is None else r[i] for r in outcomes)
                        for row in common_rows(state[i],lhs,rhs):
                            self.stats['joined_mod'+str(p)]+=1
                            if accum[i].add(row):
                                self.stats['new_mod'+str(p)]+=1
                if rank(accum)==old:
                    return state
                state=accum
        except Conflict as exc:
            self.stats['refuted']+=1
            self.last_conflict=str(exc)
            return None

    def test(self,pins,depth=0,cap=None):
        try:
            return self.infer(self.start(pins),depth,cap)
        except Conflict as exc:
            self.last_conflict=str(exc)
            return None


def cubic(raw):
    """Triple the rows and route every variable through signed copies."""
    count=Counter(v for r in raw for v in r)
    free,roots,links={}, {}, []
    n=0
    for v,d in count.items():
        roots[v]=n
        pool=[n]*3
        n+=1
        for _ in range(d-1):
            old=pool.pop()
            links.extend([(old,n),(n,n+1),(n,n+2)])
            pool.extend([n+1,n+1,n+2,n+2])
            n+=3
        free[v]=pool
    rows=links+[tuple(free[v].pop() for v in r) for r in raw*3]
    assert Counter(v for r in rows for v in r)==Counter({v:3 for v in range(n)})
    return rows,roots


def scramble(raw,index,seed):
    rr,roots=cubic(raw)
    rng=random.Random(seed)
    perm=list(range(max(v for r in rr for v in r)+1))
    rng.shuffle(perm)
    rr=[tuple(perm[v] for v in rng.sample(r,len(r))) for r in rr]
    rng.shuffle(rr)
    marks=[perm[roots[('' if (index>>j)&1 else '-')+'m'+str(j)]] for j in range(4)]
    return rr,marks


def opposite(l):
    return l[1:] if l.startswith('-') else '-'+l


def clauses_raw(names,clauses):
    rows=[(v,'-'+v) for v in names]
    for j,c in enumerate(clauses):
        assert len(c) in (3,4)
        ids=[]
        for i,l in enumerate(c):
            name=f't{j}.{i}'
            ids.append(name)
            rows.append((name,opposite(l),f'u{j}.{i}'))
        if len(c)==3:
            rows.append(tuple(ids))
        else:
            h=f'h{j}'
            rows.extend([(h,'-'+h),(ids[0],ids[1],'-'+h),(h,ids[2],ids[3])])
    return rows


def marks_list():
    return ['m'+str(i) for i in range(4)]


def old_control(index=15,seed=1):
    clauses=[(m,a,b) for m in marks_list() for a in ('a','-a') for b in ('b','-b')]
    return scramble(clauses_raw(marks_list()+['a','b'],clauses),index,seed)


def parity_graph(size,index=15,seed=1,odd=True):
    """Cubic graph on size vertices. One source bit per edge. A vertex
    requires the XOR of its incident edge bits, conditional on g=0.
    """
    assert size>=4 and size%2==0
    edges=[(i,(i+1)%size) for i in range(size)]+[(i,i+size//2) for i in range(size//2)]
    names=['x'+str(i) for i in range(len(edges))]
    clauses=[]
    for i in range(size):
        vs=[names[j] for j,e in enumerate(edges) if i in e]
        for word in product((0,1),repeat=3):
            if sum(word)%2==int(i==0 and odd):
                continue
            clauses.append(('g',)+tuple(opposite(v) if b else v for v,b in zip(vs,word)))
    raw=clauses_raw(marks_list()+['g']+names,clauses)
    raw.extend([('g','-'+m,'w'+m) for m in marks_list()])
    return scramble(raw,index,seed)


def pigeon_graph(k,index=15,seed=1,count=None,edges=None):
    """Pigeons choose among k ordinary holes and an escape gated by all marks."""
    assert k>=3
    count=k+1 if count is None else count
    raw=[(m,'-'+m) for m in marks_list()]
    for i in range(count):
        d=f'd{i}'
        for m in marks_list():
            raw.append((d,'-'+m,f'w{i}.{m}'))
        rail=[f'x{i}.{j}' for j in range(k)]
        # k choices and one escape, with private partial sums.
        prev=rail[0]
        for j in range(1,k-1):
            h=f'p{i}.{j}'
            raw.extend([(prev,rail[j],'-'+h),(h,'-'+h)])
            prev=h
        raw.append((prev,rail[-1],d))
    if edges is None:
        edges=list(combinations(range(count),2))
    for j in range(k):
        for i,a in edges:
            raw.append((f'x{i}.{j}',f'x{a}.{j}',f'w{i}.{a}.{j}'))
    return scramble(raw,index,seed)


def mark_pins(marks,word):
    return {v:(word>>i)&1 for i,v in enumerate(marks)}


def capacity(net,state,*,color_bound=None):
    """Polynomial one-sided check. Sum rows after peeling private auxiliaries,
    then cover the counted literals by certified conflict cliques.
    The input state must be valid under the pins being tested.
    An optional color_bound must return a certified chromatic lower bound
    and its proof for the incompatibility graph. Default behavior is unchanged.
    """
    fixed,comp,reach=net.close(state)
    fixed=set(fixed)
    rep={}
    for l in range(2*net.n):
        if comp[l] not in rep:
            rep[comp[l]]=l
            rep[comp[l^1]]=l^1
    normalized={}
    for k,r in enumerate(net.core):
        if fixed.intersection(r):
            continue
        a=tuple(sorted(rep[comp[l]] for l in r if (l^1) not in fixed))
        if not a:
            raise Conflict('empty residual row')
        if len(a)==2 and a[0]==a[1]^1:
            continue
        normalized[a]=k
    freq=Counter(l for r in normalized if len(r)==3 for l in r)
    S={l for l,c in freq.items() if c>=3 and c>freq[l^1]}
    if not S:
        return None
    protected={l>>1 for l in S}
    rows=set(normalized)
    # Private terms with no partner cannot cancel in a unit-weight row sum.
    occ=defaultdict(set)
    for r in rows:
        for l in r:
            occ[l>>1].add(r)
    q=[i for i in occ if i not in protected and len(occ[i])==1]
    for v in q:
        if len(occ[v])!=1:
            continue
        r=next(iter(occ[v]))
        rows.remove(r)
        for i in {l>>1 for l in r}:
            occ[i].remove(r)
            if i not in protected and len(occ[i])==1:
                q.append(i)
    counts=Counter(l for r in rows for l in r)
    const=len(rows)
    for i in set(occ).union(protected):
        l=2*i+int(2*i+1 in S)
        if counts[l]-counts[l^1]!=int(i in protected):
            return None
        const-=counts[l^1]
    if const<=0:
        return None
    # Edges are implications in the exact Boolean relaxation of the
    # forbidden pairs. Use the original SCC numbers for the signed literals.
    def clash(a,b):
        return bool((reach[comp[a]]>>comp[b^1])&1)
    closed={l:{m for m in S if m==l or clash(l,m)} for l in S}
    candidates=set()
    for l in S:
        for m in closed[l]:
            if l<m:
                t=closed[l]&closed[m]
                if all(t<=closed[a] for a in t):
                    candidates.add(tuple(sorted(t)))
    cover=[]
    unused=S.copy()
    for t in sorted(candidates,key=lambda x:(-len(x),x)):
        keep=tuple(i for i in t if i in unused)
        if len(keep)>1:
            cover.append(keep)
            unused.difference_update(keep)
    cover.extend((l,) for l in sorted(unused))
    if len(cover)>const:
        return None
    assert {l for t in cover for l in t}==S and sum(map(len,cover))==len(S)
    assert all(clash(i,j) for t in cover for i,j in combinations(t,2))
    certificate=dict(required=const,capacity=len(cover),literal_count=len(S),
                     row_ids=sorted(normalized[r] for r in rows),cliques=cover)
    if len(cover)<const:
        return dict(certificate,kind='clique')
    # Exactly one selected literal per clique. Separate the remaining
    # conflict edges into components. Several rows using one component
    # must be pairwise compatible inside it.
    row={l:i for i,t in enumerate(cover) for l in t}
    residual={l:{m for m in closed[l] if row[l]!=row[m]} for l in S}
    layers=components(residual)
    if len(layers)>=len(cover):
        return None
    compatible={i:set() for i in range(len(cover))}
    for layer in layers:
        for a,b in combinations(layer,2):
            i,j=row[a],row[b]
            if i!=j and b not in closed[a]:
                compatible[i].add(j)
                compatible[j].add(i)
    if color_bound is not None:
        vertices=set(compatible)
        incompatible={i:vertices-{i}-adj for i,adj in compatible.items()}
        demand,proof=color_bound(incompatible)
        if demand>len(layers):
            return dict(certificate,kind='proxy',layer_count=len(layers),
                        required_layers=demand,proof=proof,
                        graph={i:sorted(nbr) for i,nbr in incompatible.items()})
    for cut in [set()]+[{u} for u in compatible]:
        B={i:adj-cut for i,adj in compatible.items() if i not in cut}
        parts=components(B)
        need=0
        bounds=[]
        for part in parts:
            # One layer uses a clique of B, hence an independent set in
            # its complement. A vertex cover must hit every complement edge.
            degree=[len(part)-1-len(B[i]) for i in part]
            edges=sum(degree)//2
            delta=max(degree)
            limit=len(part)-((edges+delta-1)//delta if delta else 0)
            if not any(B[i]&B[j] for i in part for j in B[i]):
                limit=min(limit,2)
            bounds.append(limit)
            need+=(len(part)+limit-1)//limit
        if need>len(layers):
            return dict(certificate,kind='packing',layer_count=len(layers),
                        removed=sorted(cut),parts=parts,bounds=bounds,required_layers=need)
    return None


def components(adj):
    unseen=set(adj)
    out=[]
    while unseen:
        a=min(unseen)
        unseen.remove(a)
        q=[a]
        for v in q:
            for w in adj[v]:
                if w in unseen:
                    unseen.remove(w)
                    q.append(w)
        out.append(sorted(q))
    return out


def cycles(t,index=15,seed=1,hub=False,extra=0,length=5):
    """Join t disjoint odd cycles. The optional vertex is adjacent to
    every position but position zero in each cycle. extra=1 permits a coloring."""
    size=length*t+int(hub)
    edges=[]
    for a,b in combinations(range(size),2):
        if b==length*t:
            keep=a%length!=0
        else:
            keep=a//length!=b//length or (b-a)%length in (1,length-1)
        if keep:
            edges.append((a,b))
    return pigeon_graph(3*t-1+extra,index,seed,size,edges)


def harder_blocks(t,index=15,seed=1):
    """Join t copies of the triangle-free 11-vertex construction in the note."""
    def inside(i,j):
        if j==10:
            return 5<=i<=9
        return i<5 and (j-i)%5 in (1,4)
    edges=[(a,b) for a,b in combinations(range(11*t),2)
           if a//11!=b//11 or inside(a%11,b%11)]
    return pigeon_graph(4*t-1,index,seed,11*t,edges)


def screen(rows,marks,depth=1,cap=None,*,color_bound=None):
    """A positive report means the opposite bit was refuted. On an empty
    problem any reported value is harmless for single-live safe deletion."""
    try:
        net=Network(rows)
    except Conflict as exc:
        return {'result':'empty','reason':str(exc)}
    if len(marks)!=4 or not set(marks)<=net.labels.keys():
        raise ValueError('Provide four marked column IDs in low-bit-first order.')
    if depth<0 or (cap is not None and cap<1):
        raise ValueError('invalid depth or probe cap')
    rounds=[(0,None)]
    if depth:
        rounds.append((depth,cap))
    for level,limit in rounds:
        for i,m in enumerate(marks):
            for b in (0,1):
                before=net.stats.copy()
                state=net.test({m:b},level,limit)
                cert=None
                if state is not None:
                    cert=capacity(net,state,color_bound=color_bound)
                    if cert is None:
                        continue
                out=dict(result='one_side_refuted',position=i,value=1-b,excluded=b,
                         depth=level,stats=dict(net.stats-before))
                if cert:
                    out['evidence']=cert
                else:
                    out['last_conflict']=net.last_conflict
                return out
    return dict(result='abstain',stats=dict(net.stats))


def words(rows,n,pins):
    return [b for b in range(1<<n) if all((b>>i)&1==v for i,v in pins.items())
            and all(sum((b>>v)&1 for v in r)==1 for r in rows)]


def satisfies(s,point):
    v=1|(point<<1)
    return all(((a&v).bit_count()-(b&v).bit_count())%s.p==0 for a,b in s.B.values())


def check_random():
    rng=random.Random(75932)
    count=good=0
    for n in range(3,10):
        for j in range(60):
            rows=[tuple(rng.sample(range(n),rng.choice((1,2,3,3,3,3,3))))
                  for _ in range(rng.randrange(1,n+3))]
            present=sorted({v for r in rows for v in r})
            pins={i:rng.randrange(2) for i in rng.sample(present,min(j%3,len(present)))}
            yes=words(rows,n,pins)
            count+=1
            good+=bool(yes)
            try:
                net=Network(rows)
                state=net.test(pins,1+(j%8==0))
                if state is None:
                    assert not yes
                    continue
                cert=capacity(net,state)
                if cert:
                    assert not yes
                for point in yes:
                    compressed=0
                    for i,l in net.labels.items():
                        compressed|=(((point>>i)&1)^(l&1))<<(l>>1)
                    assert all(satisfies(s,compressed) for s in state)
            except Conflict:
                assert not yes
    print(f'{count} small exact-one inputs, {good} feasible, every true point preserved.')


def check_intersections():
    rng=random.Random(982)
    cases=0
    for p in (2,3):
        for _ in range(100):
            n=5
            z=Space(n,p)
            def row():
                a=b=0
                for i in range(n+1):
                    t=rng.randrange(p)
                    a|=int(t==1)<<i
                    b|=int(t==2)<<i
                return a,b
            try:
                for _ in range(rng.randrange(3)):
                    z.add(row())
                A,B=z.fork(),z.fork()
                for s in [A,B]:
                    for _ in range(rng.randrange(1,4)):
                        s.add(row())
            except Conflict:
                continue
            # A brute-force set intersection of equation spaces.
            def allrows(s):
                out={Z}
                for r in s.B.values():
                    mult=[r] if p==2 else [r,neg(r,3)]
                    out=out.union({plus(x,y,p) for x in out for y in mult})
                return out
            J=z.fork()
            for a in common_rows(z,A,B):
                J.add(a)
            assert allrows(J)==allrows(A)&allrows(B)
            cases+=1
    print(f'{cases} intersections of binary or ternary equation spaces checked exactly.')


def check_networks():
    for index in (15,2,5,8):
        rows,m=old_control(index,111+index)
        net=Network(rows)
        assert len(net.labels)==396
        assert [i for i in range(16) if net.test(mark_pins(m,i)) is not None]==[index]
        for j,v in enumerate(m):
            assert [b for b in (0,1) if net.test({v:b}) is not None]==[(index>>j)&1]
    print('396-column control: 64 words checked under four signed permutations.')
    for size in (4,8,16,24):
        rows,m=parity_graph(size,index=9,seed=105)
        net=Network(rows)
        bad={m[0]:0}
        assert net.test(bad) is not None
        net.stats.clear()
        assert net.test(bad,1) is None and not net.stats['side_refutations']
        print('Parity network',size,'raw columns',len(net.labels),'splits',
              net.stats['splits'],'independent new binary rows before contradiction',
              net.stats['new_mod2'],'contradiction',net.last_conflict)
    rows,m=parity_graph(4,index=9,seed=105,odd=False)
    assert Network(rows).test({m[0]:0},1) is not None
    print('Even parity control survives full depth 1.')
    for k in (3,4):
        rows,m=pigeon_graph(k,index=5,seed=109)
        net=Network(rows)
        assert net.test(mark_pins(m,4),k-3) is not None
        assert net.test(mark_pins(m,4),k-2) is None
        print('Complete graph',k,'colors, first rejecting depth',k-2)
    for k in (4,8,16,24):
        rows,m=pigeon_graph(k,index=5,seed=109)
        net=Network(rows)
        cert=capacity(net,net.test({m[0]:0}))
        assert cert and cert['required']==k+1 and cert['capacity']==k
        print('Clique count',len(net.labels),'columns:',cert['required'],'>',cert['capacity'])
    for t,hub in ((3,False),(3,True),(4,True),(6,False)):
        rows,m=cycles(t,index=11,seed=77,hub=hub)
        net=Network(rows)
        cert=capacity(net,net.test({m[0]:0}))
        assert cert and cert['kind']=='packing' and cert['layer_count']==3*t-1
        assert len(cert['removed'])==int(hub) and cert['required_layers']==3*t
        assert sorted(map(len,cert['parts']))==[5]*t
        print('Packing',len(net.labels),'columns, removed',int(hub),
              'row(s):',cert['required_layers'],'>',cert['layer_count'])
    for length in (7,9,13):
        rows,m=cycles(3,index=11,seed=77,length=length)
        net=Network(rows)
        cert=capacity(net,net.test({m[0]:0}))
        assert cert and cert['required_layers']==9 and cert['bounds']==[length//2]*3
        print('Odd cycle length',length,'raw columns',len(net.labels),'9 > 8.')
    for rows,m in (cycles(3,index=11,seed=77,extra=1),harder_blocks(2,index=11,seed=77)):
        net=Network(rows)
        state=net.test({m[0]:0})
        assert state is not None and capacity(net,state) is None
    print('Packing abstains on a colorable control and the two 11-vertex blocks.')


def check_width():
    for t in range(3,101):
        k=3*t-1
        h=k-2
        max_size=5*t-3
        marginal=Fraction(max_size,5*t*h)
        thinning=Fraction(1,k)/marginal
        assert 0<thinning<=1 and marginal*thinning==Fraction(1,k)
        assert (k-1)*5*t>k*(5*t-2)
        assert (k-1)*7*t<k*(7*t-2)
    # A finite orbit check for t=3. Rotate three two-color paths of length
    # four in their pentagons and permute the six color names cyclically.
    hits=Counter()
    num=0
    for shift in range(5):
        for rot in range(6):
            num+=1
            columns=[]
            for j in range(3):
                for i in range(4):
                    v=j*5+(i+shift)%5
                    c=(j*2+i%2+rot)%6
                    columns.append((v,c))
                    hits[v,c]+=1
            assert len({v for v,c in columns})==len(columns)
            for (a,c),(b,h) in combinations(columns,2):
                if c==h:
                    assert a//5==b//5 and (a-b)%5 not in (1,4)
    assert len(hits)==15*6 and all(Fraction(v,num)*Fraction(15,16)==Fraction(1,8)
                                    for v in hits.values())
    # t=3, cycles of length 7, k-1=7 named colors. Two paths, one full cycle.
    hits=Counter()
    num=0
    for block_shift in range(3):
        for shift in range(7):
            for rot in range(7):
                num+=1
                columns=[]
                for j in range(3):
                    for i in range(6+int(j==2)):
                        v=((j+block_shift)%3)*7+(i+shift)%7
                        c=(2*j+(2 if i==6 else i%2)+rot)%7
                        columns.append((v,c))
                        hits[v,c]+=1
                assert len({v for v,c in columns})==len(columns)==19
                for (a,c),(b,h) in combinations(columns,2):
                    if c==h:
                        assert a//7==b//7 and (a-b)%7 not in (1,6)
    assert len(hits)==21*7 and all(Fraction(v,num)*Fraction(147,152)==Fraction(1,8)
                                    for v in hits.values())
    print('Width for t=3..100. Explicit six- and seven-color marginal orbits checked.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json',action='store_true')
    parser.add_argument('--quick',action='store_true')
    args=parser.parse_args()
    if args.json:
        obj=json.load(sys.stdin)
        out=screen(obj['rows'],obj['marks'],obj.get('depth',1),obj.get('cap'))
        print(json.dumps(out))
    else:
        if not __debug__:
            raise RuntimeError('Checks require assertions')
        check_intersections()
        check_random()
        check_width()
        if not args.quick:
            check_networks()
        print('All checks passed.')


if __name__=='__main__':
    main()
