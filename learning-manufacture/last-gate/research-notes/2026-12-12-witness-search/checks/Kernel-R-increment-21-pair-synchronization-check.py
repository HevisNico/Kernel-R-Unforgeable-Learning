"""Public-only paired-occurrence solver; requires the increment 20 checker and NumPy.
The paired solver, control updates and involution sweeps never receive the planted witness.
"""
from collections import deque, Counter
from itertools import product
from random import Random
import importlib.util, pathlib, json, argparse
from functools import lru_cache
p=pathlib.Path(__file__).with_name('Kernel-R-increment-20-involution-consensus-check.py')
spec=importlib.util.spec_from_file_location('kr20',p); K=importlib.util.module_from_spec(spec);spec.loader.exec_module(K)
G,gm,iv,e,ti,moves=K.G,K.gm,K.iv,K.e,K.ti,K.moves

def prod3(a,b,c): return gm[gm[a][b]][c]
def solve_pos(y,z,i):
    a,b,c=z
    if i==0:return gm[gm[y][iv[c]]][iv[b]]
    if i==1:return gm[gm[iv[a]][y]][iv[c]]
    return gm[iv[gm[a][b]]][y]

def paired_graph(H,n,rng):
    occ=[[] for _ in range(n)];slots=[[-1]*3 for _ in H];pairs=[];adj=[[] for _ in H]
    for j,line in enumerate(H):
        for k,v in enumerate(line):occ[v].append((j,k))
    for v,o in enumerate(occ):
        assert len(o)==4; rng.shuffle(o); pp=[]
        for a,b in (o[:2],o[2:]):
            i=2*v+len(pp);pp.append(i)
            assert a[0]!=b[0]
            slots[a[0]][a[1]]=slots[b[0]][b[1]]=i
            adj[a[0]].append((b[0],i));adj[b[0]].append((a[0],i))
        pairs.append(tuple(pp))
    return slots,pairs,adj

def odd_cycle(adj,banned=()):
    ban=set(banned);par={}; dep={}; pe={}
    for root in range(len(adj)):
        if root in ban or root in dep:continue
        dep[root]=0;par[root]=-1; todo=deque([root])
        while todo:
            u=todo.popleft()
            for v,ed in adj[u]:
                if v in ban:continue
                if v not in dep:
                    dep[v]=dep[u]+1;par[v]=u;pe[v]=ed;todo.append(v)
                elif dep[u]%2==dep[v]%2:
                    x,y=u,v; a=[u];b=[v]; ae=[];be=[]
                    while dep[x]>dep[y]:ae.append(pe[x]);x=par[x];a.append(x)
                    while dep[y]>dep[x]:be.append(pe[y]);y=par[y];b.append(y)
                    while x!=y:
                        ae.append(pe[x]);x=par[x];a.append(x)
                        be.append(pe[y]);y=par[y];b.append(y)
                    vv=a+b[-2::-1];ee=ae+be[::-1]+[ed]
                    assert len(vv)==len(ee) and len(ee)%2==1 and len(set(vv))==len(vv)
                    return vv,ee
    return None

def barbell(adj):
    c1=odd_cycle(adj)
    if c1 is None:return None
    c2=odd_cycle(adj,c1[0])
    if c2 is None:return None
    par={v:(-1,-1) for v in c1[0]};todo=deque(c1[0]);dest=set(c2[0]);path=None
    while todo:
        u=todo.popleft()
        if u in dest:
            vv=[u];ee=[]
            while par[u][0]!=-1:
                u,ed=par[u];vv.append(u);ee.append(ed)
            path=(vv[::-1],ee[::-1]);break
        for v,ed in adj[u]:
            if v not in par:par[v]=(u,ed);todo.append(v)
    if path is None:return None
    def rotate(c,v):
        vs,es=c;i=vs.index(v);return vs[i:]+vs[:i],es[i:]+es[:i]
    c1=rotate(c1,path[0][0]);c2=rotate(c2,path[0][-1]);
    core=set(c1[0]+c2[0]+path[0]); skel=set(c1[1]+c2[1]+path[1]);
    todo=deque(sorted(core)); seen=set(core); attach=[]
    while todo:
        u=todo.popleft()
        for v,ed in adj[u]:
            if v not in seen:
                seen.add(v);skel.add(ed);attach.append((v,ed));todo.append(v)
    if len(seen)!=len(adj):return None
    assert len(skel)==len(adj)+1
    return c1,c2,path,attach,skel

class Split:
    def __init__(self,H,Y,n,rng,attempts=16):
        self.H=H;self.Y=Y;self.n=n
        for attempt in range(attempts):
            self.slots,self.pairs,self.adj=paired_graph(H,n,rng)
            self.bar=barbell(self.adj)
            if self.bar is not None:break
        if self.bar is None:raise ValueError('no certified barbell')
        self.attempt=attempt+1
        self.c1,self.c2,self.path,self.attach,self.skel=self.bar
        self.free=set(range(2*n))-self.skel
        self.free_pairs=[(a,b) for a,b in self.pairs if a in self.free and b in self.free]
    def unknown(self,j,ed,z):
        s=self.slots[j];k=s.index(ed); vals=[z[i] for i in s]
        assert all(vals[l]>=0 for l in range(3) if l!=k)
        return solve_pos(self.Y[j],vals,k)
    def fill(self,free,prev=None):
        z=[-1]*(2*self.n)
        for i in self.free:z[i]=free[i]
        for j,ed in reversed(self.attach):z[ed]=self.unknown(j,ed,z)
        def ctable(cycle,port):
            vs,es=cycle; tab={}
            for x in range(60):
                tmp=z.copy();tmp[es[0]]=x
                for i in range(1,len(vs)):tmp[es[i]]=self.unknown(vs[i],es[i],tmp)
                q=self.unknown(vs[0],port,tmp)
                tab.setdefault(q,[]).append(tuple(tmp[i] for i in es))
            assert len(tab)==45, len(tab)
            return tab
        pathv,pathe=self.path; A=ctable(self.c1,pathe[0]);B=ctable(self.c2,pathe[-1]);
        best=None; best_score=None; matched=0; branches=0
        for a,left in A.items():
            zz=z.copy(); zz[pathe[0]]=a
            for i in range(1,len(pathe)):zz[pathe[i]]=self.unknown(pathv[i],pathe[i],zz)
            b=zz[pathe[-1]]
            if b not in B:continue
            matched+=1
            for l,r in product(left,B[b]):
                branches+=1; q=zz.copy()
                for ed,x in zip(self.c1[1],l):q[ed]=x
                for ed,x in zip(self.c2[1],r):q[ed]=x
                assert min(q)>=0
                score=(self.defect(q),0 if prev is None else sum(a!=b for a,b in zip(q,prev)))
                if best_score is None or score<best_score:best_score=score;best=q
        assert matched>=30 and best is not None
        assert all(prod3(*(best[i] for i in s))==y for s,y in zip(self.slots,self.Y))
        self.last_branches=branches;self.last_ports=matched
        return best
    def random_free(self,rng):
        z={i:rng.randrange(60) for i in sorted(self.free)}
        for a,b in self.free_pairs:z[b]=z[a]
        return z
    def defect(self,z):return sum(z[a]!=z[b] for a,b in self.pairs)
    def feedback(self,z,passes=1):
        hist=[self.defect(z)]; accepted=0
        # First try one simultaneous update; then strictly improving single controls.
        free={i:z[i] for i in self.free}
        for i in self.free:
            if (i^1) not in self.free:free[i]=z[i^1]
        q=self.fill(free,z)
        if self.defect(q)<self.defect(z):z=q;accepted+=1
        hist.append(self.defect(z))
        for _ in range(passes):
            change=False
            for i in sorted(self.free):
                b=i^1
                if b in self.free or z[i]==z[b]:continue
                free={a:z[a] for a in self.free};free[i]=z[b]
                q=self.fill(free,z)
                if self.defect(q)<self.defect(z):z=q;accepted+=1;change=True
            hist.append(self.defect(z))
            if not change:break
        return z,hist,accepted
    def model(self,z):return [tuple(z[i] for i in s) for s in self.slots]

Tmask=[sum(1<<x for x in range(60) if gm[x][iv[a]] in ti) for a in range(60)]
ALL=(1<<60)-1
@lru_cache(maxsize=200000)
def domain_feasible(y,a,b,c):
    if not a or not b or not c:return False
    ds=[a,b,c]; i,j,k=sorted(range(3),key=lambda i:ds[i].bit_count())
    aa=ds[i]
    while aa:
        xbit=aa&-aa;x=xbit.bit_length()-1;aa^=xbit;bb=ds[j]
        while bb:
            ybit=bb&-bb;z=ybit.bit_length()-1;bb^=ybit
            v=[-1]*3;v[i]=x;v[j]=z;w=solve_pos(y,v,k)
            if (ds[k]>>w)&1:return True
    return False

def descent(H,Y,model,n,sweeps=2):
    """One allowed involution move per line per sweep; public local scoring."""
    B=[list(row) for row in model];occ=[[] for _ in range(n)]
    for j,line in enumerate(H):
        for i,v in enumerate(line):occ[v].append((j,i))
    def domain(v):
        d=ALL
        for j,k in occ[v]:d&=Tmask[B[j][k]]
        return d
    def match(v):
        c=Counter(B[j][i] for j,i in occ[v]);return sum(x*(x-1)//2 for x in c.values())
    D=[domain(v) for v in range(n)]; F=[int(domain_feasible(y,*(D[v] for v in line))) for line,y in zip(H,Y)]
    def stats():return {'nonempty':sum(bool(d) for d in D),'locally_feasible':sum(F),'pair_agreements':sum(match(v) for v in range(n)), 'fully_synchronized':sum(len(set(B[j][i] for j,i in occ[v]))==1 for v in range(n))}
    hist=[stats()];changes=[]
    for _ in range(sweeps):
        ch=0
        for j,line in enumerate(H):
            affected=set(k for v in line for k,_ in occ[v]); base=B[j][:];a,b,c=base;ab=gm[a][b]
            oldD=[D[v] for v in line]; bestD=oldD; bestF={k:F[k] for k in affected};best=base
            bestscore=(sum(bool(x) for x in oldD),sum(bestF.values()),sum(match(v) for v in line),sum(x.bit_count() for x in oldD))
            other_masks=[];other_counts=[]
            for v in line:
                mask=ALL;counts=Counter()
                for q,k in occ[v]:
                    if q!=j:mask&=Tmask[B[q][k]];counts[B[q][k]]+=1
                other_masks.append(mask);other_counts.append(counts)
            oldconst=sum(sum(x*(x-1)//2 for x in counts.values()) for counts in other_counts)
            for h,k,l in moves:
                x=gm[h][a];y=gm[iv[a]][gm[k][ab]];z=gm[iv[gm[x][y]]][Y[j]];cand=[x,y,z]
                if cand==base:continue
                nd=[mask&Tmask[v] for mask,v in zip(other_masks,cand)]
                nonempty=sum(bool(v) for v in nd)
                if nonempty<bestscore[0]:continue
                for v,d in zip(line,nd):D[v]=d
                ff={k:int(domain_feasible(Y[k],*(D[v] for v in H[k]))) for k in affected}
                score=(nonempty,sum(ff.values()),oldconst+sum(counts[x] for counts,x in zip(other_counts,cand)),sum(v.bit_count() for v in nd))
                if score>bestscore:bestscore=score;best=cand;bestD=nd;bestF=ff
            B[j]=best
            for v,d in zip(line,bestD):D[v]=d
            for k,f in bestF.items():F[k]=f
            if best!=base:ch+=1
            assert prod3(*B[j])==Y[j]
            assert all(gm[x][iv[y]] in ti for x,y in zip(best,base))
        changes.append(ch);hist.append(stats())
    return [tuple(x) for x in B],hist,changes

def decode(H,Y,B,n):
    res,w=K.decode(H,[G[i] for i in Y],[tuple(G[i] for i in z) for z in B],set(),n)
    if w is not None:assert all(K.p3(w[a],w[b],w[c])==G[y] for (a,b,c),y in zip(H,Y))
    return res

def benchmark(sizes,trials,passes,sweeps):
    runs=[]
    for n in sizes:
        for t in range(trials):
            rng=Random(2100+100*n+t);H=K.host(n,rng); W=[rng.randrange(60) for _ in range(n)]; Y=[prod3(W[a],W[b],W[c]) for a,b,c in H]
            try:s=Split(H,Y,n,rng)
            except ValueError:
                row=dict(n=n,trial=t,status='UNKNOWN_NO_BARBELL');runs.append(row);print(row,flush=True);continue
            z=s.fill(s.random_free(rng));initial=s.defect(z); ports=s.last_ports
            initres=decode(H,Y,s.model(z),n)
            z2,hist,acc=s.feedback(z,passes);res2=decode(H,Y,s.model(z2),n)
            B,h2,changes=descent(H,Y,s.model(z2),n,sweeps);res3=decode(H,Y,B,n)
            row=dict(n=n,trial=t,status='PAIRED',attempt=s.attempt,cycle_lengths=[len(s.c1[0]),len(s.c2[0])],path_length=len(s.path[1]),free_edges=len(s.free),free_pairs=len(s.free_pairs),port_intersection=ports,initial_defect=initial,feedback_defects=hist,feedback_accepted=acc,one_step_initial=initres,one_step_feedback=res2,involution_scores=h2,involution_changes=changes,one_step_final=res3)
            runs.append(row);print(n,t,'defects',hist,'feasible lines',[x['locally_feasible'] for x in h2],'decodes',initres['status'],res2['status'],res3['status'],flush=True)
    return runs

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--sizes',nargs='+',type=int,default=[9,12,30,60,120]);p.add_argument('--trials',type=int,default=3);p.add_argument('--passes',type=int,default=1);p.add_argument('--sweeps',type=int,default=2);p.add_argument('--out',default='Kernel-R-increment-21-pair-synchronization-results.json');args=p.parse_args()
    r=benchmark(args.sizes,args.trials,args.passes,args.sweeps)
    pathlib.Path(args.out).write_text(json.dumps({'runs':r,'parameters':vars(args)},indent=2)+'\n')
    print(Counter((a['status'],a.get('one_step_final',{}).get('status')) for a in r))
