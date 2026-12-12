"""Exact degree-two counting and reconstruction, with pinned variables.
No nonlinear master, no supplied witness. Uses the finite-group table of inc20.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random
import pathlib, importlib.util, json, time
P=pathlib.Path(__file__).parent
spec=importlib.util.spec_from_file_location('kr20',P/'Kernel-R-increment-20-involution-consensus-check.py')
K=importlib.util.module_from_spec(spec);spec.loader.exec_module(K)
G,M,I,E=K.G,K.gm,K.iv,K.e
q=len(G)

def mul(*a):
    z=E
    for x in a:z=M[z][x]
    return z

def inverse(w):
    return [I[t] if isinstance(t,int) else (t[0],-t[1]) for t in reversed(w)]

def norm(w):
    out=[]
    for t in w:
        if isinstance(t,int):
            if t==E:continue
            if out and isinstance(out[-1],int):
                t=M[out.pop()][t]
            if t!=E:out.append(t)
        else:out.append(t)
    return out

def val(w,a):
    return mul(*(t if isinstance(t,int) else a[t[0]] if t[1]==1 else I[a[t[0]]] for t in w))

# Entries are (multiplicity, one witness) or just multiplicity if witness=False.
SQ={};COM={};CJ={a:{} for a in range(q)}
for u in range(q):
    z=M[u][u];n,_=SQ.get(z,(0,()));SQ[z]=(n+1,(u,))
    for v in range(q):
        z=mul(u,v,I[u],I[v]);n,_=COM.get(z,(0,()));COM[z]=(n+1,(u,v))
        z=mul(u,v,I[u]);n,_=CJ[v].get(z,(0,()));CJ[v][z]=(n+1,(u,))
assert len(SQ)==45 and len(COM)==60

def counts(tab):return {x:n for x,(n,_) in tab.items()}
def constant(x,wit):return {x:(1,{})} if wit else {x:1}

def combine(A,B,wit):
    out={}
    if wit:
        for a,(na,wa) in A.items():
            for b,(nb,wb) in B.items():
                z=M[a][b]
                if z in out:out[z]=(out[z][0]+na*nb,out[z][1])
                else:out[z]=(na*nb,{**wa,**wb})
    else:
        for a,na in A.items():
            for b,nb in B.items():
                z=M[a][b];out[z]=out.get(z,0)+na*nb
    return out

def pair_positions(w):
    p=defaultdict(list)
    for i,t in enumerate(w):
        if not isinstance(t,int):p[t[0]].append(i)
    assert all(len(x)==2 for x in p.values())
    return p

def nc(w,wit):
    # Iterative stack for a word with noncrossing, oppositely signed pairs.
    cur=constant(E,wit);stack=[]
    for t in w:
        if isinstance(t,int):cur=combine(cur,constant(t,wit),wit);continue
        x,s=t
        if stack and stack[-1][0]==x:
            _,ss,left=stack.pop();assert ss==-s
            out={}
            if wit:
                for a,(na,wa) in cur.items():
                    for g,(nb,(u,)) in CJ[a].items():
                        if g in out:out[g]=(out[g][0]+na*nb,out[g][1])
                        else:out[g]=(na*nb,{**wa,x:u if ss==1 else I[u]})
            else:
                for a,na in cur.items():
                    for g,(nb,_) in CJ[a].items():out[g]=out.get(g,0)+na*nb
            cur=combine(left,out,wit)
        else:
            stack.append((x,s,cur));cur=constant(E,wit)
    assert not stack
    return cur

def word_distribution(w,wit=False):
    """Return exact distribution of all assignments, and optionally witnesses.
    Record invertible variable changes; eliminate a square or a commutator at each step.
    """
    w=norm(w);original=w.copy();records=[];nvars=len(pair_positions(w))
    while True:
        p=pair_positions(w);same=next(((x,i,j) for x,(i,j) in p.items() if w[i][1]==w[j][1]),None)
        if same:
            x,i,j=same; C=w[:i];A=w[i+1:j];B=w[j+1:];sig=w[i][1]
            records.append(('sq',x,sig,C,A))
            w=norm(C+inverse(A)+B);continue
        # All pairs have opposite signs. Find interlaced positions.
        ps=sorted((i,j,x) for x,(i,j) in p.items());cross=None
        for k,(i,j,x) in enumerate(ps):
            for l,r,y in ps[k+1:]:
                if l>=j:break
                if j<r:cross=(i,l,j,r,x,y);break
            if cross:break
        if not cross:break
        i,l,j,r,x,y=cross; C=w[:i];A=w[i+1:l];B=w[l+1:j];D=w[j+1:r];F=w[r+1:]
        records.append(('com',x,w[i][1],y,w[l][1],C,A,B,D))
        w=norm(C+D+B+A+F)
    cur=nc(w,wit)
    for rec in reversed(records):
        table=SQ if rec[0]=='sq' else COM
        out={}
        if not wit:
            cur=combine(counts(table),cur,False);continue
        for g,(ng,( *uv,)) in table.items():
            for h,(nh,a) in cur.items():
                z=M[g][h]
                if z in out:
                    out[z]=(out[z][0]+ng*nh,out[z][1]);continue
                if rec[0]=='sq':
                    _,x,s,C,A=rec;c,d=val(C,a),val(A,a);u=uv[0]
                    xx=mul(I[c],u,c,I[d]);b={**a,x:xx if s==1 else I[xx]}
                else:
                    _,x,s,y,t,C,A,B,D=rec;c,aa,bb,dd=map(lambda z:val(z,a),(C,A,B,D));kk=mul(dd,bb,aa);hh=M[c][kk];U,V=uv
                    xx=mul(kk,I[hh],U,hh,I[aa]);yy=mul(I[hh],V,hh,I[aa],I[bb]);b={**a,x:xx if s==1 else I[xx],y:yy if t==1 else I[yy]}
                out[z]=(ng*nh,b)
        cur=out
    if wit:
        assert all(len(a)==nvars and val(original,a)==z for z,(n,a) in cur.items())
        assert sum(n for n,a in cur.values())==q**nvars
    else:assert sum(cur.values())==q**nvars
    return cur

def paired_count(slots,Y,pins={},wit=False):
    # Substitute fixed group letters; each other edge appears in precisely two rows.
    m=len(slots);rows=[norm([pins[i] if i in pins else (i,1) for i in row]+[I[y]]) for row,y in zip(slots,Y)]
    occ=defaultdict(list)
    for j,row in enumerate(slots):
        for i in row:
            if i not in pins:occ[i].append(j)
    adj=[[] for _ in slots]
    for ed,(a,b) in occ.items():
        assert a!=b;adj[a].append((b,ed));adj[b].append((a,ed))
    seen=set();total=1;assignment=dict(pins);components=[]
    for root in range(m):
        if root in seen:continue
        seen.add(root);order=[root];par={};ped={};comp_records=[]
        for a in order:
            for b,ed in adj[a]:
                if b not in seen:seen.add(b);order.append(b);par[b]=a;ped[b]=ed
        for a in reversed(order[1:]):
            ed=ped[a];w=rows[a];i=next(i for i,t in enumerate(w) if not isinstance(t,int) and t[0]==ed);s=w[i][1]
            assert sum(not isinstance(t,int) and t[0]==ed for t in w)==1
            expr=norm(inverse(w[:i])+inverse(w[i+1:]))
            if s==-1:expr=inverse(expr)
            b=par[a];w=rows[b];i=next(i for i,t in enumerate(w) if not isinstance(t,int) and t[0]==ed);ss=w[i][1]
            rows[b]=norm(w[:i]+(expr if ss==1 else inverse(expr))+w[i+1:]);comp_records.append((ed,expr))
        word=rows[root];dist=word_distribution(word,wit);entry=dist.get(E,(0,{}) if wit else 0)
        count=entry[0] if wit else entry
        components.append({'lines':len(order),'non_tree_edges':len(pair_positions(word)),'count':str(count)})
        if count==0:return 0,None,components
        total*=count
        if wit:
            aa=dict(entry[1])
            for ed,expr in reversed(comp_records):aa[ed]=val(expr,aa)
            assignment.update(aa)
    if wit:
        assert all(mul(*(assignment[i] for i in row))==y for row,y in zip(slots,Y))
    return total,assignment if wit else None,components

def word_controls(rng):
    # Independent exhaustive enumeration, including all sign and interlacing patterns.
    tests=0
    for n,reps in [(0,4),(1,20),(2,40),(3,2)]:
        for _ in range(reps):
            w=[(i,rng.choice((-1,1))) for i in range(n) for _ in range(2)];rng.shuffle(w)
            word=[]
            for t in w:word.extend([rng.randrange(q),t])
            word.append(rng.randrange(q))
            expected=Counter(val(word,dict(enumerate(a))) for a in product(range(q),repeat=n))
            actual=word_distribution(word,True);assert {g:k for g,(k,_) in actual.items()}==expected
            assert word_distribution(word,False)==expected;tests+=1
    return tests

def greedy(slots,Y,order,policy='max',base_pins={}):
    pins=dict(base_pins);hist=[];calls=0
    for v in order:
        tab=[]
        for g in range(q):
            p={**pins,2*v:g,2*v+1:g};c,_,_=paired_count(slots,Y,p);calls+=1
            if c:tab.append((c,g))
        if not tab:return {'status':'STUCK','pinned':len(hist)+len(base_pins)//2,'blocked_vertex':v,'calls':calls,'history':hist,'pins':pins}
        c,g=max(tab) if policy=='max' else min(tab)
        pins.update({2*v:g,2*v+1:g});hist.append({'vertex':v,'letter':g,'number_of_extendable_values':len(tab),'paired_completions':str(c)})
    c,z,_=paired_count(slots,Y,pins,True);assert c==1 and z==pins
    return {'status':'VERIFIED','pinned':len(order)+len(base_pins)//2,'calls':calls+1,'history':hist,'word':[pins[2*v] for v in range(len(slots)*3//4)]}

if __name__=='__main__':
    rng=Random(2301);res={'word_exhaustive_controls':word_controls(rng),'square_values':len(SQ),'commutator_values':len(COM)}
    print('word controls',res,flush=True)
    # Small exact network count: two rows share all three edge variables, with arbitrary orders and targets.
    net_tests=0
    for _ in range(12):
        slots=[[0,1,2],rng.sample([0,1,2],3)];Y=[rng.randrange(q),rng.randrange(q)]
        expected=sum(mul(*(a[i] for i in slots[0]))==Y[0] and mul(*(a[i] for i in slots[1]))==Y[1] for a in product(range(q),repeat=3))
        c,z,_=paired_count(slots,Y,{},True);assert c==expected;net_tests+=1
    res['network_exhaustive_controls']=net_tests;print('net controls',net_tests,flush=True)
    row=json.loads((P/'Kernel-R-increment-22-all-moves-results.json').read_text());slots=row['slots'];Y=row['targets'];n=len(row['base'])//2
    c,z,comps=paired_count(slots,Y,{},True);assert c>0
    res['explicit_initial_count']=str(c);res['explicit_components']=comps
    print('explicit paired count',c,flush=True)
    res['explicit_greedy_max']=greedy(slots,Y,list(range(n)))
    print('explicit greedy max',res['explicit_greedy_max']['status'],res['explicit_greedy_max']['pinned'],flush=True)
    res['explicit_greedy_min']=greedy(slots,Y,list(range(n)),'min')
    print('explicit greedy min',res['explicit_greedy_min']['status'],res['explicit_greedy_min']['pinned'],flush=True)
    # Use the known YES certificate solely to construct a controlled test of the oracle's exact semantics.
    W=row['W'] if 'W' in row else [0,27,16,56,47,43,0,15,54]
    true_chain=[]
    for i in range(n+1):
        pins={e:W[e//2] for e in range(2*i)};c,z,_=paired_count(slots,Y,pins,True);assert c>0
        true_chain.append(str(c))
    assert true_chain[-1]=='1';res['known_true_pin_counts']=true_chain
    # Search for a fixed wrong pin with a paired extension and a non-extendable later equality.
    for g in range(q):
        if g==W[0]:continue
        pins={0:g,1:g};c,z,_=paired_count(slots,Y,pins,True)
        if c:
            x=greedy(slots,Y,list(range(1,n)),base_pins=pins)
            if x['status']=='STUCK':res['wrong_pin_control']={'value':g,'count':str(c),'greedy':x};break
    print('wrong pin control',res.get('wrong_pin_control',{}).get('value'),flush=True)
    # Independent exact full-consensus count using a two-letter peeling set.
    from itertools import combinations
    H=row['host'];solutions=[]
    for seed in combinations(range(n),2):
        known=set(seed);steps=[]
        while True:
            old=len(known)
            for j,line in enumerate(H):
                miss=set(line)-known
                if len(miss)==1:
                    v=miss.pop();known.add(v);steps.append((j,v))
            if len(known)==old:break
        if len(known)==n:break
    else:raise ValueError('no two-letter peeling set for the finite control')
    for letters in product(range(q),repeat=2):
        a=dict(zip(seed,letters))
        for j,v in steps:
            line=H[j];i=line.index(v);l=mul(*(a[x] for x in line[:i]));r=mul(*(a[x] for x in line[i+1:]));a[v]=mul(I[l],Y[j],I[r])
        if all(mul(*(a[v] for v in h))==y for h,y in zip(H,Y)):solutions.append([a[v] for v in range(n)])
    assert len(solutions)==1 and solutions[0]==W
    base=row['base'];syn={v for v in range(n) if base[2*v]==base[2*v+1]};wrong=[v for v in sorted(syn) if base[2*v]!=W[v]]
    assert len(syn)==len(wrong)==5
    res['explicit_full_count']={'seed_vertices':seed,'assignments_tested':q**2,'solutions':solutions,'wrong_initial_synchronized_vertices':wrong}
    res['finite_group_convolution']={'square_count_hist':dict(Counter(n for n,v in SQ.values())), 'commutator_count_hist':dict(Counter(n for n,v in COM.values())), 'two_squares_equals_commutator_counts':combine(counts(SQ),counts(SQ),False)==counts(COM)}
    assert res['finite_group_convolution']['two_squares_equals_commutator_counts']
    # Complete bounded-pin exchange control: release at most one old equality,
    # preserve the actual values of the retained vertices, add release_count+1
    # equalities with arbitrary values, allow unrestricted remaining pair edges.
    oldpins={2*v+k:base[2*v] for v in syn for k in (0,1)}
    cnt,_,_=paired_count(slots,Y,oldpins);assert cnt==1
    calls=0;found=None
    for rel in (0,1):
        for R in combinations(sorted(syn),rel):
            pp={2*v+k:base[2*v] for v in syn-set(R) for k in (0,1)}
            for A in combinations(sorted(set(range(n))-syn),rel+1):
                for vv in product(range(q),repeat=len(A)):
                    p2={**pp,**{2*v+k:g for v,g in zip(A,vv) for k in (0,1)}}
                    c,_,_=paired_count(slots,Y,p2);calls+=1
                    if c:
                        _,z,_=paired_count(slots,Y,p2,True)
                        found={'released':R,'added':A,'values':vv,'count':str(c),'score':sum(z[2*v]==z[2*v+1] for v in range(n))};break
                if found:break
            if found:break
        if found:break
    assert found is None and calls==108240
    res['bounded_pin_exchange']={'initial_conditioned_count':str(cnt),'release_budget':1,'exact_count_calls':calls,'improving_endpoint':found}
    print('full consensus count',len(solutions),'one-release count queries',calls,'improvement',found,flush=True)
    out=P/'Kernel-R-increment-23-quadratic-word-results.json';out.write_text(json.dumps(res,indent=2)+'\n')
