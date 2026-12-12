"""Independent finite checks. Run with Python 3.10+ and assertions enabled."""
from itertools import product
from random import Random
from collections import Counter
import json
from pathlib import Path
import gated as g
import gated_families as f
import sampler


def brute(F,n):
    for bits in product((0,1),repeat=3*n):
        if g.valid(F,dict(enumerate(bits,1))):
            return True
    return False


def tiny():
    rng=Random(3925)
    counts=Counter()
    for n,patterns in ((2,range(256)),(4,[rng.getrandbits(32) for i in range(64)])):
        for mask in patterns:
            F=[]
            for j,k in product(range(n),repeat=2):
                i=(j+k)%n
                pos=2*(n*j+k)
                F.extend(f.pair(1+i,n+1+j,2*n+1+k,(mask>>pos)&1,(mask>>(pos+1))&1))
            answer=brute(F,n)
            result=g.solve(F)
            assert result["status"]==("SAT" if answer else "UNSAT")
            if answer:
                assert g.valid(F,result["assignment"])
            counts[answer]+=1
    print("Small full arrays:",sum(counts.values()),"brute-force comparisons,",counts[True],"SAT and",counts[False],"UNSAT.")
    assert g.solve([(1,2,-3)])["status"]=="ABSTAIN"


def oracle_controls(n,labels):
    # Independent exhaustive enumeration of all control words, followed by
    # a breadth-first parity check, without the solver's data structures.
    for controls in product((0,1),repeat=n):
        graph=[[] for _ in range(2*n)]
        for j,k in product(range(n),repeat=2):
            if controls[(j+k)%n]!=int(2*j>=n):
                graph[j].append((n+k,labels[j,k]))
                graph[n+k].append((j,labels[j,k]))
        labels_out={}
        ok=True
        for start in range(2*n):
            if start in labels_out:
                continue
            labels_out[start]=0
            todo=[start]
            for a in todo:
                for b,q in graph[a]:
                    bit=q^labels_out[a]
                    if b in labels_out:
                        if labels_out[b]!=bit:
                            ok=False
                            break
                    else:
                        labels_out[b]=bit
                        todo.append(b)
                if not ok:
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def negatives():
    rng=Random(13981)
    counts=Counter()
    for n in (6,8,10):
        for trial in range(8):
            cells=list(product(range(n),repeat=2))
            labels={t:rng.randrange(2) for t in cells}
            if trial==0:
                labels={t:0 for t in cells}
            rows=[]
            for j,k in cells:
                rows.extend(f.pair(1+(j+k)%n,1+n+j,1+2*n+k,int(2*j>=n),labels[j,k]))
            answer=oracle_controls(n,labels)
            for budget in (0,None):
                result=g.solve(rows,budget=budget)
                assert result["status"]==("SAT" if answer else "UNSAT")
                if answer:
                    assert g.valid(rows,result["assignment"])
            counts[answer]+=1
    assert counts[False]>0 and counts[True]>0
    print("Independent control-word oracle, quick pass on and off:",
          counts[True],"SAT and",counts[False],"UNSAT.")


def planted():
    for n,kind,holes in ((16,"xor",0),(64,"xor",0),(16,"add",0),(32,"add",4),
                         (64,"xor",8),(256,"xor",0)):
        clauses,target,errors=f.noisy(n,latin=kind,holes=holes)
        assert g.valid(clauses,target)
        result=g.solve(clauses,quick_only=True)
        assert result["separated"] and result["status"]=="SAT"
        assert g.valid(clauses,result["assignment"])
        print("Planted",kind,"n",n,"holes per side vertex",holes,
              "clauses",len(clauses),"sign mismatches",errors,
              "distance",result["distance"],"search nodes",result["counts"]["quick_nodes"])
    saved=json.loads(Path(__file__).with_name("noisy16.json").read_text())
    rows = saved["clauses"]
    assert rows == [list(c) for c in f.noisy(16)[0]]
    assert g.solve(rows, quick_only=True, budget=0)["status"] == "ABSTAIN"
    assert g.solve(rows, budget=0)["status"] == "SAT"
    disconnected = f.pair(1, 3, 5, 0, 0) + f.pair(2, 4, 6, 1, 1)
    assert g.solve(disconnected)["status"] == "ABSTAIN"
    print("Capped and disconnected trials abstained. Full search solved the order-16 fixture.")


def recovery_cases():
    # Disable the preliminary search, so each low-degree orientation is tested.
    for off in ("row-low","column-low"):
        for seed in range(4):
            rows,x,_=f.noisy(16,seed,mode=off,relabel=False)
            result=g.solve(rows,quick_only=True,budget=0)
            assert result["method"]=="low degree" and g.valid(rows,result["assignment"])
    print("Low-degree step: 8 verified solutions with the quick pass disabled.")
    # Exercise the votes on an imperfect guessed control vector as well.
    F,x,_=f.noisy(128,26,mode="row-low",relabel=False)
    x[1]=1
    # Build clauses with the perturbed planted word and the same off bits.
    a=g.Array(F)
    rows=[]
    for i,y,z,p,q in a.rows:
        if x[i+1]!=p:
            q=x[a.nodes[y]] ^ x[a.nodes[z]]
        rows.extend(f.pair(i+1,a.nodes[y],a.nodes[z],p,q))
    ans=g.Array(rows).low(Counter())
    assert ans and g.valid(rows,ans)
    print("Low-degree step with one wrong predicted control: verified at n=128.")
    # Check individual endgame responsibilities on true components.
    for seed in range(10):
        F,w,_=f.noisy(32,seed,relabel=False)
        a=g.Array(F)
        ctrl={i:w[v] for i,v in enumerate(a.x)}
        uf=g.Parities(2*a.n)
        for i,b in ctrl.items():
            uf=a.with_gate(uf,i,b)
            assert uf is not None
        final=a.finish(uf,ctrl,Counter())
        assert final and g.valid(F,final)
        fixed={j:w[v] for j,v in enumerate(a.nodes) if j not in {0,2,37}}
        final=a.complete_large(fixed,{},Counter())
        assert final and g.valid(F,final)
    print("Dense completion: 10 component-orientation checks and 10 partial completions.")


def reductions():
    tests=[([(1,2,3)],1), ([(1,2,3),(-1,2,-3)],2),
           (list(product([1,-1],[2,-2],[3,-3])),1)]
    for F,t in tests:
        rows,info=f.reduce_sat(F,t)
        n=info["n"]
        arr=g.Array(rows)
        assert arr.n==n and len(rows)==2*n*n
        assert all(len(group)==n for group in arr.by_gate)
        assert 2*t<=arr.distance<=2*t+3
        assert not arr.separated
        assert g.solve(rows, budget=0)["status"] == "ABSTAIN"
        # The original four-cycle constraints must be actual clauses in the dense array.
        full=set(rows)
        for i,u,v,p,q in info["edges"]:
            y=n+1+2*info["L"]*u
            z=2*n+1+2*info["L"]*v
            assert set(f.pair(i+1,y,z,p,q))<=full
        successes=0
        for word in product((0,1),repeat=3):
            ctrl=dict(enumerate(word,1))
            ok=g.valid(F,ctrl)
            large=f.extend_base(info,ctrl)
            assert ok==(large is not None)
            if ok:
                successes+=1
                assert g.valid(rows,large)
            # Reverse check enumerates the sixteen possibilities on each designated cycle.
            reverse=True
            for j in range(len(F)):
                edges=info["edges"][4*j:4*j+4]
                if not any(all(ctrl[i+1]==p or (v[a%4]^v[b%4])==q for i,a,b,p,q in edges)
                           for v in product((0,1),repeat=4)):
                    reverse=False
            assert reverse==ok
        print("Reduction M",len(F),"n",n,"distance",arr.distance,"extended assignments",successes,"of 8.")
    assert not successes


def sampler_check():
    # Test the trace method itself at small sample counts, without claiming
    # the full asymptotic epsilon at these deliberately reduced lengths.
    checked=0
    for n in (3,4,7):
        matchings=[[(i,(i+j)%n) for i in range(n) if (i+j*3)%5] for j in range(n)]
        p=3
        steps=13
        seq,blocks=sampler.trace_sample(matchings,p,steps)
        assert len(seq)==steps
        total=0
        for r,block in enumerate(blocks):
            actual=[[0]*n for _ in range(n)]
            for choice in seq:
                for i in range(n):
                    if r==n:
                        actual[i][(i+choice)%n]+=n
                if r<n:
                    for i,j in matchings[(choice+r)%n]:
                        actual[i][j]+=n
            if r==n:
                actual=[[a-steps for a in row] for row in actual]
            else:
                for group in matchings:
                    for i,j in group:
                        actual[i][j]-=steps
            assert actual==block
            gram=sampler.mul(sampler.transpose(block),block)
            moment=sampler.power(gram,p)
            total+=2*sum(row[i] for i,row in enumerate(moment))
            checked+=1
        assert total<=2*n*(n+1)*((4*p*p+6*p*steps)*4*n*n)**p
    print("Trace sampler: all",checked,"matrix blocks checked at toy lengths.")


def reference():
    import parity_repair as baseline
    import stress
    import transfer_bridge as bridge
    import anchored as tw
    for n in (16,64,256):
        F,w=stress.instance(n)
        assert g.valid(F,w)
        labels=baseline.observed(F)
        assert sum((sum(w[v] for v in s)&1)!=b for s,b in labels.items())==2
        ans=g.solve(F,quick_only=True)
        assert ans["status"]=="SAT" and g.valid(F,ans["assignment"])
        print("Stress n",n,"clauses",len(F),"verified in",ans["counts"]["quick_nodes"],"search nodes.")
    for n,holes in ((16,0),(64,0),(64,8)):
        F,w,errors=f.noisy(n,holes=holes)
        labels=baseline.observed(F)
        physical=sum((sum(w[v] for v in s)&1)!=b for s,b in labels.items())
        assert physical==errors
        assert baseline.recover(F) is None
        sol=g.solve(F,quick_only=True)["assignment"]
        assert g.valid(F,sol)
        print("Majority repair abstained, gated witness checked: n",n,"holes",holes,"discrepancies",errors)
        if n==16:
            inst=tw.compile_formula(F,k=5)
            table,supports,method=bridge.build(inst)
            assert method=='verified constant'
            assert max(map(len,supports))==0
            assert all(not tw.bad(inst["rows"],t) for t in table)
            print("Anchored compiler: actual width 0, all output rows checked.")
    fixture = json.loads(Path(__file__).with_name("fixture.json").read_text())
    assert g.solve(fixture["clauses"])["status"]=="ABSTAIN"
    inst=tw.compile_formula(fixture["clauses"])
    table,sup,mode=bridge.build(inst)
    assert mode=="weighted fallback" and max(map(len,sup))==0
    assert all(not tw.bad(inst["rows"],t) for t in table)
    print("The unpaired 60-clause fixture used the weighted fallback, verified width 0.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tiny()
    negatives()
    planted()
    recovery_cases()
    reductions()
    sampler_check()
    reference()
    print("All checks passed.")
