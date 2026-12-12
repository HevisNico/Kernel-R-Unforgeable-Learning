"""Reproducible checks for the degree-three boundary and the rounding lemma.

Python >=3.10, no dependencies. The exact branching routine is for small
cross-checks only. The rounding tests construct witnesses for sampled integer
objectives. They do not enumerate a Chvatal-Gomory closure.
"""
from collections import defaultdict, Counter, deque
from fractions import Fraction as F
from itertools import product, combinations
import random


def positive_exact_one(clauses, n):
    """Atoms 0,...,n-1 are the old variables. Literals use signed 1-based IDs."""
    rows = []
    neg = {}
    next_id = n
    def fresh():
        nonlocal next_id
        a = next_id
        next_id += 1
        return a
    def complement(a):
        if a not in neg:
            b = fresh()
            neg[a],neg[b] = b,a
            rows.append((a,b))
        return neg[a]
    for v in range(n):
        complement(v)
    for c in clauses:
        if len(c)<3:
            raise ValueError('This test compiler expects clauses of width >= 3.')
        ts = []
        for lit in c:
            x = abs(lit)-1
            t,u = fresh(),fresh()
            rows.append((t,complement(x) if lit>0 else x,u))
            ts.append(t)
        # A partial sum is a bit. Its complement completes an exact-one row.
        carry = ts[0]
        for t in ts[1:-2]:
            new = fresh()
            rows.append((carry,t,complement(new)))
            carry = new
        rows.append((carry,ts[-2],ts[-1]))
    return rows,next_id


def compile_graph(clauses,n,detail=False):
    """A right row lists its left neighbors. Each left vertex has degree three."""
    rows,atoms = positive_exact_one(clauses,n)
    rows = rows*3
    uses = Counter(v for row in rows for v in row)
    free,prototype,link = {},[],[]
    for v in range(atoms):
        assert uses[v] and uses[v]%3==0
        left = len(prototype)
        prototype.append((v,1))
        ends = [left]*3
        for _ in range(uses[v]//3-1):
            old = ends.pop()
            mid = len(prototype)
            prototype.extend([(v,-1),(v,1),(v,1)])
            link.extend([(old,mid),(mid,mid+1),(mid,mid+2)])
            ends += [mid+1]*2+[mid+2]*2
        free[v]=ends
    body = [tuple(free[a].pop() for a in row) for row in rows]
    assert not any(free.values())
    right = link+body
    assert all(len(set(row)) == len(row) in (2,3) for row in right)
    assert Counter(v for row in right for v in row)==Counter({v:3 for v in range(len(prototype))})
    # Any edge at a positive copy of each original bit can be marked.
    marks = [next((u,r) for r,row in enumerate(right) for u in row
                  if prototype[u]==(j,1)) for j in range(4)]
    return (right,marks,prototype) if detail else (right,marks)


def incidence_feasible(left_count, right_count, edges, targets, modulus, fixed):
    """Polynomial case. Return None if a residual count is ambiguous."""
    residual = list(targets)
    unfixed = []
    for edge in edges:
        u,v = edge
        v += left_count
        if edge in fixed:
            residual[u] -= fixed[edge]
            residual[v] -= fixed[edge]
        else:
            unfixed.append((u,v))
    degrees = Counter(x for edge in unfixed for x in edge)
    bounds = []
    for i,b in enumerate(residual):
        counts = [k for k in range(degrees[i]+1) if (k-b)%modulus==0]
        if not counts:
            return False
        if len(counts)>1:
            return None
        bounds.append(counts[0])
    lsum = sum(bounds[:left_count])
    if lsum!=sum(bounds[left_count:]):
        return False
    source,sink = left_count+right_count,left_count+right_count+1
    cap=[defaultdict(int) for _ in range(sink+1)]
    for i,b in enumerate(bounds):
        if i<left_count:
            cap[source][i]=b
        else:
            cap[i][sink]=b
    for u,v in unfixed:
        cap[u][v]+=1
    for _ in range(lsum):
        q = deque([source])
        parent = {source:None}
        while q and sink not in parent:
            u=q.popleft()
            for v,w in cap[u].items():
                if w and v not in parent:
                    parent[v]=u
                    q.append(v)
        if sink not in parent:
            return False
        v=sink
        while v!=source:
            u=parent[v]
            cap[u][v]-=1
            cap[v][u]+=1
            v=u
    return True


def graph_feasible(right,marks,j):
    """Independent exact test for small graphs of the compiled form.
    Collapse only left degree-3 vertices with target 0 mod 3, then branch.
    """
    uses=defaultdict(list)
    for r,row in enumerate(right):
        for u in row:
            uses[u].append(r)
    assert all(len(entries)==3 for entries in uses.values())
    def search(a,pending):
        while pending:
            u,b = pending.pop()
            if u in a:
                if a[u]!=b:
                    return False
                continue
            a[u]=b
            for r in uses[u]:
                row=right[r]
                one=sum(a.get(v,0) for v in row)
                todo=[v for v in row if v not in a]
                if one>1 or (not todo and not one):
                    return False
                if one:
                    pending.extend((v,0) for v in todo)
                elif len(todo)==1:
                    pending.append((todo[0],1))
        if len(a)==len(uses):
            return True
        u=next(v for v in uses if v not in a)
        return any(search(dict(a),[(u,b)]) for b in (0,1))
    return search({},[(u,(j>>i)&1) for i,(u,r) in enumerate(marks)])


def check_graph():
    rng=random.Random(6320)
    # All choices of left bits can be read from degree 0 or 3. Check small
    # systems also by enumerating every edge pattern independently.
    all_edges = list(product(range(3),repeat=2))
    for k in range(100):
        edges=rng.sample(all_edges,rng.randrange(1,10))
        targets=[rng.randrange(4) for _ in range(6)]
        fixed={e:rng.randrange(2) for e in edges if rng.random()<.25}
        if k%2==0:
            sol={e:fixed.get(e,rng.randrange(2)) for e in edges}
            targets=[sum(v for e,v in sol.items() if e[i//3]==i%3) for i in range(6)]
        got=incidence_feasible(3,3,edges,targets,4,fixed)
        want=any(all(e not in fixed or fixed[e]==v for e,v in zip(edges,values))
                 and all(sum(v for e,v in zip(edges,values) if e[i//3]==i%3)==t
                         for i,t in enumerate(targets))
                 for values in product(range(2),repeat=len(edges)))
        assert want==got
    print('100 degree-flow tests against full edge enumeration passed.')
    for i in range(40):
        n = 5
        cs=[]
        for _ in range(rng.randrange(3,16)):
            cs.append(tuple(v if rng.randrange(2) else -v for v in rng.sample(range(1,n+1),3)))
        right,marks=compile_graph(cs,n)
        expected = {bits&15 for bits in range(1<<n) if all(
            any(bool(bits>>(abs(t)-1)&1)==(t>0) for t in clause) for clause in cs)}
        observed = {j for j in range(16) if graph_feasible(right,marks,j)}
        assert observed==expected
    print('Every prefix preserved in 40 CNFs, 640 graph decisions.')
    # An explicit pin with both signs on the padding variables.
    for i in range(16):
        cs=[((k+1) if (i>>k)&1 else -(k+1), 5*a, 6*b)
            for k,a,b in product(range(4),(-1,1),(-1,1))]
        right,marks=compile_graph(cs,6)
        assert [j for j in range(16) if graph_feasible(right,marks,j)]==[i]
    print('All 16 singleton live sets preserved.')


def matching_decomposition(groups):
    """Edge-colour two copies of each group with M colours.

    A group's entries are signed literals on distinct, currently free variables.
    Return M assignments, each giving two distinct slots for each group.
    All chosen underlying variables in one assignment are distinct.
    """
    if not groups:
        return [[]]
    M=len(groups[0])
    left=[{} for _ in range(2*len(groups))]
    right=defaultdict(dict)
    for u in range(len(left)):
        assert len({abs(l) for l in groups[u//2]})==M
        for pos,lit in enumerate(groups[u//2]):
            v=abs(lit)
            alpha=next(a for a in range(M) if a not in left[u])
            beta=next(b for b in range(M) if b not in right[v])
            # Swap two colours on the alternating path starting at the left.
            # The right endpoint v cannot be on this path.
            if beta in left[u]:
                path=[]
                x=u
                while beta in left[x]:
                    y,k=left[x][beta]
                    assert y!=v
                    path.append((x,y,k,beta,alpha))
                    if alpha not in right[y]:
                        break
                    x,k=right[y][alpha]
                    path.append((x,y,k,alpha,beta))
                for i,j,k,c,_ in path:
                    del left[i][c]
                    del right[j][c]
                for i,j,k,_,c in path:
                    left[i][c]=(j,k)
                    right[j][c]=(i,k)
            assert beta not in left[u] and beta not in right[v]
            left[u][beta]=(v,pos)
            right[v][beta]=(u,pos)
    assert all(sorted(k for v,k in row.values())==list(range(M)) for row in left)
    return [[(left[2*i][a][1],left[2*i+1][a][1])
             for i in range(len(groups))] for a in range(M)]


def witness(d,groups,beta,gamma):
    """Produce a predecessor attaining at least the rounded-up objective.
    Constant terms and terms from settled clauses can be dropped.
    """
    M=10*d
    assert all(len(c)==M and len(set(map(abs,c)))==M for c in groups)
    averages=[F(sum(coef),M) for coef in gamma]
    baseline=F(sum(beta.values()),2)+sum(averages)
    rare=[i for i,row in enumerate(gamma) if row.count(max(row))<5*d]
    if len(rare)>=2*d:
        objective=F(sum(beta.values()),2)+sum(
            F(sum(sorted(row,reverse=True)[:d]),d) for row in gamma)
        assert objective>=baseline+1
        return 'many'
    choices=matching_decomposition([groups[i] for i in rare])
    average=F(0)
    best=None
    for pairs in choices:
        pinned={}
        def pin(lit,val):
            assert abs(lit) not in pinned
            pinned[abs(lit)]=val if lit>0 else 1-val
        group_score=sum(max(row) for c,row in enumerate(gamma) if c not in rare)
        for i,(a,b) in zip(rare,pairs):
            pin(groups[i][a],1)
            pin(groups[i][b],0)
            group_score+=gamma[i][a]
        value=group_score+sum(t*pinned.get(v,F(1,2)) for v,t in beta.items())
        average+=value
        if value.denominator!=1:
            v=next(v for v,t in beta.items() if v not in pinned and t%2)
            pin(v,int(beta[v]>0))
            value+=F(abs(beta[v]),2)
        assert value.denominator==1 and len(pinned)<=4*d-1
        for i,row in enumerate(gamma):
            if i not in rare:
                high=max(row)
                assert sum(x==high and abs(l) not in pinned for x,l in
                           zip(row,groups[i]))>=d
        best=value if best is None else max(best,value)
    assert average>=len(choices)*baseline and best>=baseline
    return 'few'


def check_rounding():
    rng=random.Random(168)
    cases=Counter()
    for d,repeat in ((2,120),(3,24),(20,2)):
        M=10*d
        for step in range(repeat):
            n=M+rng.randrange(3)
            beta={v:rng.randint(-6,6) for v in range(1,n+1)}
            groups,gamma=[],[]
            for c in range(2*d+3):
                vs=rng.sample(list(beta),M)
                groups.append([v if rng.randrange(2) else -v for v in vs])
                if c<(step%(2*d+2) if d<20 else 2*d-1+step):
                    vals=[rng.randrange(-5,2) for _ in vs]
                    for slot in rng.sample(range(M),rng.randrange(1,5*d)):
                        vals[slot]=4
                else:
                    vals=[2]*M
                    for slot in rng.sample(range(M),rng.randrange(0,5*d+1)):
                        vals[slot]=-1
                gamma.append(vals)
            cases[witness(d,groups,beta,gamma)]+=1
    print('Rounding witnesses for overlapping signed supports:',dict(cases))


def padded(original,n,k):
    result=[]
    for clause in original:
        variables=range(n+1,n+k+1)
        n+=k
        for signs in product((-1,1),repeat=k):
            result.append(tuple(clause)+tuple(t*i for i,t in zip(variables,signs)))
    return result,n


def shuffled_graph(right,marks,seed):
    rng=random.Random(seed)
    left=list(range(1+max(max(r) for r in right)))
    rng.shuffle(left)
    p=list(range(len(right)))
    rng.shuffle(p)
    result=[None]*len(p)
    for i,rs in enumerate(right):
        new=[left[v] for v in rs]
        rng.shuffle(new)
        result[p[i]]=tuple(new)
    return result,[(left[u],p[r]) for u,r in marks]


def recover_cnf(right,marks):
    """Recognize the tree projection in the note, given only graph and marks.

    Raises ValueError outside the recognized form. The output is a signed
    CNF and four signed interface literals. No variable correspondence is read.
    """
    def require(ok):
        if not ok:
            raise ValueError('Graph outside the checked projection rules')
    degree=Counter(u for row in right for u in row)
    require(all(v==3 for v in degree.values()))
    require(len(marks)==4 and all(u in right[r] for u,r in marks))
    opposite=defaultdict(list)
    for row in right:
        require(len(set(row))==len(row) in (2,3))
        if len(row)==2:
            a,b=row
            opposite[a].append(b)
            opposite[b].append(a)
    label={}
    for u in degree:
        if u in label:
            continue
        label[u]=u+1
        q=[u]
        for x in q:
            for y in opposite[x]:
                if y not in label:
                    label[y]=-label[x]
                    q.append(y)
                require(label[y]==-label[x])
    pins=[label[u] for u,_ in marks]
    rows=list({tuple(sorted((label[u] for u in row),key=abs))
               for row in right if len(row)==3})
    uses=defaultdict(list)
    for i,row in enumerate(rows):
        require(len(set(map(abs,row)))==3)
        for lit in row:
            uses[abs(lit)].append((i,lit))
    high={v for v in uses if len(uses[v])>2}
    require(all(abs(j) in high or not uses[abs(j)] for j in pins))
    leaf={}
    for i,row in enumerate(rows):
        support=[lit for lit in row if abs(lit) in high]
        counts=sorted(len(uses[abs(lit)]) for lit in row)
        if support:
            require(len(support)==1 and counts[:2]==[1,2])
            leaf[i]=support[0]
        else:
            require(counts==[2,2,2])
    adj=defaultdict(list)
    for occ in uses.values():
        if len(occ)!=2:
            continue
        (a,s),(b,t)=occ
        require(not (a in leaf and b in leaf))
        require((s==t)==(a in leaf or b in leaf))
        adj[a].append(b)
        adj[b].append(a)
    seen=set()
    scopes=defaultdict(set)
    for start in range(len(rows)):
        if start in seen:
            continue
        q=[start]
        seen.add(start)
        for i in q:
            for other in adj[i]:
                if other not in seen:
                    seen.add(other)
                    q.append(other)
        require(sum(len(adj[i]) for i in q)==2*(len(q)-1))
        lits=[-leaf[i] for i in q if i in leaf]
        require(3<=len(lits)==len(set(map(abs,lits))))
        scopes[tuple(sorted(map(abs,lits)))].add(tuple(sorted(lits,key=abs)))
    original=[]
    for support,group in scopes.items():
        fixed=set(next(iter(group)))
        for clause in group:
            fixed.intersection_update(clause)
        require(len(group)==1<<(len(support)-len(fixed)))
        original.append(tuple(sorted(fixed,key=abs)))
    return original,pins


def lifted_check(clauses,n,right,prototype,j,rational):
    """Construct an LP witness or an unrestricted integer witness at a pinned j.
    This test uses the special four-unit formula, with seven padding variables.
    """
    val=[(j>>i)&1 for i in range(4)]
    val += [F(1,2) if rational else 0]*(n-4)
    val.extend([1-x for x in val[:n]])
    for c in clauses:
        ts=[]
        for k,l in enumerate(c):
            b=val[abs(l)-1]
            truth=b if l>0 else 1-b
            t=(F(1,7) if k>=1 else 0) if rational else int(k==1)
            val.extend([t,truth-t])
            ts.append(t)
        carry=ts[0]
        for t in ts[1:-2]:
            carry+=t
            val.extend([carry,1-carry])
    left=[val[v] if sign>0 else 1-val[v] for v,sign in prototype]
    if rational:
        assert all(0<=v<=1 for v in left)
    else:
        assert all(isinstance(v,int) for v in left)
    assert all(sum(left[x] for x in row)==1 for row in right)


def check_projection():
    original=[(1,),(2,),(3,),(4,)]
    clauses,n=padded(original,4,7)
    right,marks,prototype=compile_graph(clauses,n,True)
    # Affine equality violations are checked exactly with fractions.
    for j in range(16):
        for rational in (True,False):
            lifted_check(clauses,n,right,prototype,j,rational)
    g,m=shuffled_graph(right,marks,731)
    recovered,pins=recover_cnf(g,m)
    assert set(recovered)=={(lit,) for lit in pins}
    print(len(clauses),'long clauses,',len(prototype),'left vertices,',
          len(right),'right vertices,',3*len(prototype),'edges.')
    print('All 16 LP lifts and all 16 unbounded integer lifts verified.')
    print('Recovered four positive units from scrambled graph. Live index 15.')
    rng=random.Random(631)
    for turn in range(12):
        original=[tuple(v if turn>>i&1 else -v for i,v in enumerate(
            rng.sample(range(1,5),3))) for c in range(7)]
        clauses,n=padded(original,4,2+turn%3)
        g,m=shuffled_graph(*compile_graph(clauses,n),seed=turn)
        rec,pins=recover_cnf(g,m)
        def normalize(l):
            p=next(x for x in pins if abs(l)==abs(x))
            return (1+pins.index(p))*(1 if p==l else -1)
        assert Counter(frozenset(map(normalize,r)) for r in rec)==Counter(map(frozenset,original))
    print('Recovered all source clauses up to signed renaming on 12 further tests.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions to run the finite checks.')
    check_graph()
    check_rounding()
    check_projection()
