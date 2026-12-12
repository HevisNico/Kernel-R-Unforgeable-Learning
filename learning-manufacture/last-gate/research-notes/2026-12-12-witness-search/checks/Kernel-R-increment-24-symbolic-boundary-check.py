"""Symbolic elimination of a paired network with free-valued consensus vertices.
Exact finite group arithmetic. Requires the increment 20/21/23 Python modules.
No planted witness is passed to the symbolic solver.
"""
from collections import defaultdict, Counter
from itertools import product
from random import Random
import importlib.util, pathlib, json, time
PTH=pathlib.Path(__file__).parent

def load(name,file):
    s=importlib.util.spec_from_file_location(name,PTH/file)
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
Q=load('q23','Kernel-R-increment-23-quadratic-word-check.py')
A=load('a21','Kernel-R-increment-21-pair-synchronization-check.py')
G,M,I,E=Q.G,Q.M,Q.I,Q.E
q=len(G)

# Class algebra for support computations. No numerical character approximation.
CL=[];cid={}
for g in range(q):
    if g in cid:continue
    C=frozenset(Q.CJ[g]);j=len(CL);CL.append(C)
    for h in C:assert h not in cid;cid[h]=j
NC=len(CL);ALL=(1<<NC)-1;ONE=1<<cid[E]
assert NC==5

def mask(S):
    S=set(S);out=0
    for i,C in enumerate(CL):
        if S&C:assert C<=S;out|=1<<i
    return out
CM=[[mask(M[a][b] for a in A0 for b in B0) for B0 in CL] for A0 in CL]
MP=[[0]*(ALL+1) for _ in range(ALL+1)]
for a in range(ALL+1):
    for b in range(ALL+1):
        v=0
        for i in range(NC):
            if a>>i&1:
                for j in range(NC):
                    if b>>j&1:v|=CM[i][j]
        MP[a][b]=v
SQM=mask(Q.SQ);COMM=mask(Q.COM)
assert COMM==ALL and MP[SQM][SQM]==ALL
NONTRIV=[1<<i for i in range(NC) if 1<<i!=ONE]

# Tokens: group constant int; ('f', edge, sign) for an unpaired-free edge;
# ('p', original vertex, sign) for the common letter of a required equality.
# 'p' tokens are formal constants with respect to the free edge elimination.
def inv(w):
    return [I[t] if isinstance(t,int) else (t[0],t[1],-t[2]) for t in reversed(w)]

def norm(w):
    out=[]
    for t in w:
        if isinstance(t,int):
            if t==E:continue
            if out and isinstance(out[-1],int):t=M[out.pop()][t]
            if t!=E:out.append(t)
        elif t[0]=='p' and out and not isinstance(out[-1],int) and out[-1]==('p',t[1],-t[2]):
            out.pop()
        else:out.append(t)
    return out

def fpos(w):
    p=defaultdict(list)
    for i,t in enumerate(w):
        if not isinstance(t,int) and t[0]=='f':p[t[1]].append(i)
    assert all(len(s)==2 for s in p.values());return p

def deps(w):return {t[1] for t in w if not isinstance(t,int) and t[0]=='p'}

def value(w,a):
    z=E
    for t in w:
        if isinstance(t,int):g=t
        else:
            assert t[0]=='p';g=a[t[1]] if t[2]==1 else I[a[t[1]]]
        z=M[z][g]
    return z

def reduce_word(w):
    """Symbolic normal form: k squares, h commutators, and boundary words.
    Only free variables are removed. A pin token is treated as a constant.
    """
    w=norm(w);r=len(fpos(w));k=h=0
    while True:
        p=fpos(w)
        same=next(((i,j) for x,(i,j) in p.items() if w[i][2]==w[j][2]),None)
        if same is not None:
            i,j=same;w=norm(w[:i]+inv(w[i+1:j])+w[j+1:]);k+=1;continue
        ps=sorted((i,j,x) for x,(i,j) in p.items());cross=None
        for a,(i,j,x) in enumerate(ps):
            for l,s,y in ps[a+1:]:
                if l>=j:break
                if j<s:cross=(i,l,j,s);break
            if cross:break
        if cross is None:break
        i,l,j,s=cross
        C,A0,B,D,F=w[:i],w[i+1:l],w[l+1:j],w[j+1:s],w[s+1:]
        w=norm(C+D+B+A0+F);h+=1
    # Noncrossing opposite-sign free pairs. Each stack frame stores the product
    # of the tokens directly at that nesting depth, ignoring inner conjugations.
    stack=[];outer=[];current=outer;inner=[]
    for t in w:
        if isinstance(t,int) or t[0]=='p':current.append(t);continue
        x,s=t[1:]
        if stack and stack[-1][0]==x:
            xx,ss,parent=stack.pop();assert ss==-s
            inner.append(norm(current));current=parent
        else:
            stack.append((x,s,current));current=[]
    assert not stack and current is outer and r==k+2*h+len(inner)
    outer=norm(outer)
    return k,h,outer,inner,r

class Factor:
    def __init__(self,w,lines):
        self.k,self.h,self.outer,self.inner,self.r=reduce_word(w)
        self.lines=lines
        self.outdeps=deps(self.outer)
        self.indep=[deps(b) for b in self.inner]
        self.scope=set(self.outdeps)
        for D in self.indep:self.scope|=D
        self.static=ONE
        for _ in range(self.k):self.static=MP[self.static][SQM]
        for _ in range(self.h):self.static=MP[self.static][COMM]
        for b,D in zip(self.inner,self.indep):
            if not D:self.static=MP[self.static][1<<cid[value(b,{})]]
        self.universal=(self.static==ALL)
    def state(self,a):
        """None: all extensions satisfy this factor. False: impossible.
        Otherwise return the unassigned variables on which it may depend.
        """
        s=self.static
        if s==ALL:return None
        unknown=set()
        for b,D in zip(self.inner,self.indep):
            if not D:continue
            U=D-a.keys()
            if U:unknown|=U
            else:
                s=MP[s][1<<cid[value(b,a)]]
                if s==ALL:return None
        unknown|=self.outdeps-a.keys()
        if unknown:return unknown
        return None if s & (1<<cid[I[value(self.outer,a)]]) else False
    def count(self,a):
        # Symbolic count, evaluated at this one common-value assignment.
        d={value(self.outer,a):1}
        for _ in range(self.k):d=Q.combine(d,Q.counts(Q.SQ),False)
        for _ in range(self.h):d=Q.combine(d,Q.counts(Q.COM),False)
        for b in self.inner:d=Q.combine(d,Q.counts(Q.CJ[value(b,a)]),False)
        assert sum(d.values())==q**self.r
        return d.get(E,0)


def compile_network(slots,Y,required):
    required=set(required);rows=[];occ=defaultdict(list)
    for j,(row,y) in enumerate(zip(slots,Y)):
        w=[]
        for ed in row:
            if ed//2 in required:w.append(('p',ed//2,1))
            else:w.append(('f',ed,1));occ[ed].append(j)
        rows.append(norm(w+[I[y]]))
    adj=[[] for _ in slots]
    for ed,(a,b) in occ.items():
        assert a!=b
        adj[a].append((b,ed));adj[b].append((a,ed))
    seen=set();factors=[]
    for root in range(len(rows)):
        if root in seen:continue
        order=[root];seen.add(root);par={};ped={}
        for a in order:
            for b,ed in adj[a]:
                if b not in seen:seen.add(b);order.append(b);par[b]=a;ped[b]=ed
        for a in reversed(order[1:]):
            ed=ped[a];w=rows[a];i=next(i for i,t in enumerate(w) if not isinstance(t,int) and t[:2]==('f',ed));s=w[i][2]
            expr=norm(inv(w[:i])+inv(w[i+1:]))
            if s==-1:expr=inv(expr)
            b=par[a];w=rows[b];i=next(i for i,t in enumerate(w) if not isinstance(t,int) and t[:2]==('f',ed));s=w[i][2]
            rows[b]=norm(w[:i]+(expr if s==1 else inv(expr))+w[i+1:])
        factors.append(Factor(rows[root],order))
    # Across every boundary word, a common value occurs at most four times.
    occp=Counter(t[1] for f in factors for w in [f.outer]+f.inner for t in w if not isinstance(t,int))
    assert all(k<=4 for k in occp.values())
    assert sum(f.r for f in factors)==len(occ)-len(rows)+len(factors)
    return factors

def active_scope(factors):
    b=set()
    for f in factors:
        if not f.universal:b|=f.scope
    return b

def interaction_blocks(factors):
    # Union scopes of non-universal factors; no coupling across the components.
    adj=defaultdict(set)
    for f in factors:
        if f.universal:continue
        for v in f.scope:adj[v]|=f.scope
    seen=set();blocks=[]
    for root in sorted(adj):
        if root in seen:continue
        order=[root];seen.add(root)
        for v in order:
            for w in adj[v]:
                if w not in seen:seen.add(w);order.append(w)
        blocks.append(set(order))
    return blocks

def summary(factors):
    b=active_scope(factors);u=[f for f in factors if f.universal]
    blocks=interaction_blocks(factors)
    return {'interaction_blocks':len(blocks),'largest_interaction_block':max(map(len,blocks),default=0),'components':len(factors),'universally_feasible_components':len(u),'lines_in_universally_feasible_components':sum(len(f.lines) for f in u),'active_boundary_vertices':len(b),'largest_active_factor_scope':max([len(f.scope) for f in factors if not f.universal] or [0]),'squares':sum(f.k for f in factors),'commutators':sum(f.h for f in factors),'inner_words':sum(len(f.inner) for f in factors)}


def solve(slots,Y,required,preferred=None,cap=20000):
    """Exact decision if search completes, otherwise UNKNOWN (not NO).
    Reoptimizes every required equality value; preferences are not pins.
    """
    required=set(required);preferred=preferred or {};fs=compile_network(slots,Y,required)
    active=[f for f in fs if not f.universal];nodes=0;tests=0;aborted=False
    def dfs(a,local):
        nonlocal nodes,tests,aborted
        if nodes>=cap:aborted=True;return None
        nodes+=1;a=dict(a)
        while True:
            doms={};interest=Counter();pending=False
            for f in local:
                st=f.state(a);tests+=1
                if st is False:return None
                if st is None:continue
                pending=True
                for v in st:interest[v]+=1
                if len(st)==1:
                    v=next(iter(st));cand=doms.get(v,set(range(q)));good=set()
                    for g in cand:
                        if f.state({**a,v:g}) is not False:good.add(g)
                        tests+=1
                    if not good:return None
                    doms[v]=good
            if not pending:return a
            forced={v:next(iter(d)) for v,d in doms.items() if len(d)==1}
            if forced:a.update(forced);continue
            v=min(interest,key=lambda v:(len(doms.get(v,range(q))),-interest[v],v));d=doms.get(v,set(range(q)))
            pref=preferred.get(v,E);order=sorted(d,key=lambda g:(g!=pref,g))
            for g in order:
                b=dfs({**a,v:g},local)
                if b is not None:return b
                if aborted:return None
            return None
    a={}
    if any(f.state({}) is False for f in active if not f.scope):a=None
    else:
        for block in interaction_blocks(fs):
            local=[f for f in active if f.scope & block]
            assert all(f.scope<=block for f in local)
            b=dfs({},local)
            if b is None:a=None;break
            a.update(b)
    s=summary(fs);s.update({'nodes':nodes,'factor_tests':tests,'required':sorted(required)})
    if a is None:s['status']='UNKNOWN' if aborted else 'UNSAT';return s
    a.update({v:preferred.get(v,E) for v in required-a.keys()})
    assert all(f.state(a) is None for f in fs)
    pins={ed:a[v] for v in required for ed in (2*v,2*v+1)}
    cnt,z,_=Q.paired_count(slots,Y,pins,True);assert cnt>0 and z is not None
    n=len(slots)*3//4;word=[z[i] for i in range(2*n)]
    assert all(Q.mul(*(word[i] for i in row))==y for row,y in zip(slots,Y))
    assert all(word[2*v]==word[2*v+1] for v in required)
    syn=[v for v in range(n) if word[2*v]==word[2*v+1]]
    s.update({'status':'VERIFIED','common_values':a,'paired_word':word,'actual_synchronized_vertices':syn,'count_at_chosen_values':str(cnt)})
    return s


def main():
    rng=Random(2401);out={}
    # Exact finite group support checks, including sharp worst-case class threshold.
    hist={};cur={ONE}
    for r in range(1,5):
        cur={MP[a][b] for a in cur for b in NONTRIV}
        hist[str(r)]=sorted({sum(len(C) for i,C in enumerate(CL) if a>>i&1) for a in cur})
    assert cur=={ALL};assert all(MP[MP[SQM][a]][b]==ALL for a in NONTRIV for b in NONTRIV)
    out['class_supports']={'class_sizes':list(map(len,CL)),'r_nontrivial_classes_support_sizes':hist,'square_plus_two_nontrivial_classes_full':True}
    print('class support checks',out['class_supports'],flush=True)
    # Compare symbolic factor counts to the old exact count oracle on random targets,
    # arbitrary symbolic common letters (not necessarily honest), random masks.
    checks=0;positive=0
    for n in (6,9,12,30,60):
        for trial in range(3):
            H=Q.K.host(n,rng);slots,_,_=A.paired_graph(H,n,rng);Y=[rng.randrange(q) for _ in slots]
            for r in (0,n//4,n//2,n):
                required=set(rng.sample(range(n),r));fs=compile_network(slots,Y,required)
                for _ in range(3):
                    a={v:rng.randrange(q) for v in required};c=1
                    for f in fs:
                        z=f.count(a);assert (z>0)==(f.state(a) is None);c*=z
                    pins={ed:a[v] for v in required for ed in (2*v,2*v+1)}
                    d,_,_=Q.paired_count(slots,Y,pins);assert c==d
                    positive+=c>0;checks+=1
    out['oracle_checks']={'comparisons':checks,'positive_counts':positive};print('symbolic count comparisons',checks,positive,flush=True)
    # Previous strict-local-maximum control. Keep every old equality, free all old values.
    row=json.loads((PTH/'Kernel-R-increment-22-all-moves-results.json').read_text());slots=row['slots'];Y=row['targets'];base=row['base'];n=len(base)//2
    old={v for v in range(n) if base[2*v]==base[2*v+1]};pref={v:base[2*v] for v in old};runs=[]
    for v in sorted(set(range(n))-old):
        s=solve(slots,Y,old|{v},pref,cap=20000)
        assert s['status']=='VERIFIED';assert old|{v}<=set(s['actual_synchronized_vertices']);s['added_vertex']=v;s['old_common_values_changed']=sum(int(s['common_values'][u]!=pref[u]) for u in old);runs.append(s)
        print('old equalities preserved +',v,'nodes',s['nodes'],'changed',s['old_common_values_changed'],'score',len(s['actual_synchronized_vertices']),flush=True)
    full=solve(slots,Y,set(range(n)),pref,cap=20000);assert full['status']=='VERIFIED' and len(full['actual_synchronized_vertices'])==n
    out['explicit_control']={'old':sorted(old),'runs':runs,'full':full};print('full explicit',full['nodes'],full['common_values'],flush=True)
    no=json.loads((PTH/'Kernel-R-increment-21-exact-controls-results.json').read_text())['no_word']
    nno=len(no['H'])*3//4 if 'H' in no else 9
    rejected=solve(no['paired_slots'],no['Y'],set(range(nno)),cap=20000)
    assert rejected['status']=='UNSAT' and no['exact_witness_count']==0
    out['no_control']=rejected;print('independent NO control',rejected['nodes'],flush=True)
    # Structural scaling: no solver supplied with W. Assess active constraints at
    # nested random sets of free-valued equality vertices on planted words.
    sc=[]
    for n in (30,60,120,300,1200):
        for trial in range(4):
            seed=240000+100*n+trial;rr=Random(seed);H=Q.K.host(n,rr);W=[rr.randrange(q) for _ in range(n)];Y=[Q.mul(*(W[v] for v in h)) for h in H];slots,_,adj=A.paired_graph(H,n,rr);order=list(range(n));rr.shuffle(order)
            # Sort adjacency by matched slot positions, not original variable or pair IDs.
            # This implements the label-independent skeleton choice in the proof.
            for j in range(len(adj)):
                adj[j].sort(key=lambda ve:(ve[0],slots[j].index(ve[1]),slots[ve[0]].index(ve[1])))
            bar=A.barbell(adj);free_pair_count=None
            if bar is not None:
                skel=bar[-1];ps={v for v in range(n) if 2*v not in skel and 2*v+1 not in skel};free_pair_count=len(ps)
                fs=compile_network(slots,Y,ps)
                # Structural full support of this skeleton follows from the barbell theorem;
                # the symbolic sufficient test may be weaker. Verify a concrete arbitrary pin set.
                a={v:rr.randrange(q) for v in ps};pins={ed:a[v] for v in ps for ed in (2*v,2*v+1)}
                c,z,_=Q.paired_count(slots,Y,pins,True);assert c>0 and z is not None
            for p in (0.1,0.2,0.3,0.4,0.6,0.8,1):
                req=set(order[:round(p*n)]);fs=compile_network(slots,Y,req);s=summary(fs);s.update({'n':n,'trial':trial,'seed':seed,'fraction':p,'required_count':len(req),'barbell_free_pairs':free_pair_count});sc.append(s)
                # Actually solve sparse/easy cases, and never describe larger interfaces as impossible.
                if s['largest_interaction_block']<=10 and p<=0.3:
                    z=solve(slots,Y,req,cap=2000);s['solve_status']=z['status'];s['solve_nodes']=z['nodes'];s['verified_actual_consensus']=len(z.get('actual_synchronized_vertices',[])) if z['status']=='VERIFIED' else None
                    assert z['status']!='UNSAT' # planted input
            print('scale',n,trial,'barbell free pairs',free_pair_count,'active scopes',[x['active_boundary_vertices'] for x in sc[-7:]],'max blocks',[x['largest_interaction_block'] for x in sc[-7:]],flush=True)
    out['scaling']=sc
    path=PTH/'Kernel-R-increment-24-symbolic-boundary-results.json';path.write_text(json.dumps(out,indent=2)+'\n')
    print('wrote',path,flush=True)

if __name__=='__main__':main()
