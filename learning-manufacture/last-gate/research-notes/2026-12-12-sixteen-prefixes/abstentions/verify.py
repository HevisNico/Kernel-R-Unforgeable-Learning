"""Independent finite checks + PR 63 regressions. Use python3 -B verify.py."""
from pathlib import Path
from itertools import product, combinations
from random import Random
import json, sys
import safe_delete as sd
from color_floor import color_floor
import kernel_r_public_choice as original
import families as f
import choice63, affine_join as a, prism

ROOT = Path(__file__).resolve().parent
P = sd.batch()
if not __debug__:
    raise RuntimeError("Run without -O")

def report(case, **data):
    print(json.dumps(dict(case=case, **data)),flush=True)

def independent(F):
    """Exact prefix mask by signed-bitset DPLL. No producer functions."""
    db = [(sum(1<<(x-1) for x in c if x>0),
           sum(1<<(-x-1) for x in c if x<0)) for c in F]
    def exists(yes,no,db):
        while True:
            pos = neg = 0
            rest = []
            for a,b in db:
                if a & yes or b & no:
                    continue
                a &= ~no
                b &= ~yes
                if not (a|b):
                    return False
                if (a|b).bit_count()==1:
                    pos |= a
                    neg |= b
                else:
                    rest.append((a,b))
            if pos & neg:
                return False
            if not rest:
                return True
            if not pos|neg:
                a,b = min(rest,key=lambda pair:(pair[0]|pair[1]).bit_count())
                bit = (a|b)&-(a|b)
                return exists(yes|bit,no,rest) or exists(yes,no|bit,rest)
            yes |= pos
            no |= neg
            db = rest
    return [i for i in range(16) if exists(i,15^i,db)]

def graphs():
    total = 0
    def fits(g, k, v, colors):
        if v==len(g):
            return True
        used = {colors[u] for u in g[v] if u<v}
        return any(fits(g,k,v+1,colors+[c]) for c in range(k) if c not in used)
    for n in range(7):
        pairs = list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            g = {i:set() for i in range(n)}
            for j,(u,v) in enumerate(pairs):
                if mask>>j & 1:
                    g[u].add(v)
                    g[v].add(u)
            floor,_ = color_floor(g)
            assert 0 <= floor <= n
            if n:
                assert not fits(g,floor-1,0,[])
            total += 1
    report("all labeled simple graphs through six vertices", graphs=total)

def small():
    rng = Random(63)
    count = 0
    for case in range(384):
        k = 4+case%2
        n = rng.randint(k,8)
        B = rng.sample(list(product((0,1), repeat=k)),16)
        F = [tuple(x if rng.randrange(2) else -x
                   for x in rng.sample(range(1,n+1),rng.randint(1,4)))
             for _ in range(rng.randrange(1,32))]
        if case%11==0:
            s=rng.choice(B)
            F += [(i+1 if b else -(i+1),) for i,b in enumerate(s)]
        models = [w for w in product((0,1),repeat=n)
                  if all(any(w[abs(x)-1]==int(x>0) for x in c) for c in F)]
        alive = {B.index(w[:k]) for w in models if w[:k] in B}
        count += len(alive)==1
        for result in (sd.decide(F,B),sd.exact(*sd.prepare(F,B))):
            assert result["index"] is None or alive!={result["index"]}
        if case<64:
            assert sd.trim_sat(F,n,complete=True)["status"]==("sat" if models else "unsat")
    report("small CNF enumeration",batches=384,single_live=count,full_runs=64)

def compare_encodings():
    # The same source used by check_choice63.masks, in its original order.
    base=[(k,5*a,6*b) for k,a,b in product(range(1,5),(-1,1),(-1,1))]
    assert independent(base)==[15]
    old=original.wrap(base)
    new=f.shield(base)
    assert len(old)==5272 and len(new)==2012
    assert choice63.project(old)["candidates"]==[15]
    assert choice63.project(new)["candidates"]==list(range(16))
    literals={x for c in new for x in c}
    pure={x for x in literals if abs(x)>4 and -x not in literals}
    assert len(pure)==10
    recovered=choice63.project(sd.reduce_cnf(new,pure))
    assert recovered["exact"] and recovered["candidates"]==[15]
    first=sd.decide(old,P)
    second=sd.decide(new,P)
    assert first["method"]=="projection" and first["index"]==0
    assert second["method"]=="unknown"
    report("same 16 source clauses",old=first,new=second)

def regressions():
    F=choice63.dimacs(ROOT.parent/"projective31.cnf")
    assert len(choice63.solve(F)["candidates"])==16
    d=sd.decide(F,P)
    c=sd.private_cut(F,P)
    r=sd.trim_sat(F,31,probes=0,repair=False,cover_limit=500,
                  packing_rule=False,project=False,pairs=False,mod=False)
    assert c["targets"]==[1,2,4] and c["nodes"]==18
    assert d["index"]==c["index"]==0 and r["word"]==(1,)*31 and r["calls"]==406
    assert r["exact_calls"]==0 and all(any(x>0 for x in row) for row in F)
    report("projective31",standard=d,cover=c,deletions=r["calls"],exact_calls=0)
    rows,marks=a.old_control()
    G=sd.encode_exact_one(rows,marks)
    d=sd.decide(G,P)
    check=a.screen(rows,marks,depth=0)
    assert check["result"]=="one_side_refuted" and check["excluded"]==d["index"]==0
    report("396 columns",clauses=len(G),result=d)
    G=prism.family(8,24,8)[0]
    d=sd.decide(G,P)
    L=set(d.pop("literals"))
    assert not any(-x in L for x in L) and all(L.intersection(c) for c in G)
    assert sd.pins(P[d["live"]])<=L and d["live"]!=d["index"]
    report("prism",clauses=len(G),result=d)
    rows,marks=a.harder_blocks(2,index=11,seed=77)
    assert a.screen(rows,marks,depth=0)["result"]=="abstain"
    public=json.loads((ROOT.parent/"transfer-blocks-9569.json").read_text())
    assert json.loads(json.dumps(dict(rows=rows,marks=marks)))==public
    d=a.screen(**public,depth=0,color_bound=color_floor)
    cert=d["evidence"]
    assert d["excluded"]==0 and cert["kind"]=="proxy"
    assert cert["required_layers"]==8 and cert["layer_count"]==7
    report("9569 columns",delete=0,required=8,available=7,proof=cert["proof"])
    for G,method in [(f.disjunctive(),"cover"),(f.parity_case(),"projection"),
                     (f.colors(),"packing"),(f.colors(shadow=True),"layers"),
                     (f.cycles_case(),"layers")]:
        d=sd.decide(G,P)
        assert d["method"]==method and d["index"]==0
        report("synthetic",clauses=len(G),method=method,delete=0)
    G=choice63.dimacs(ROOT/"random80.cnf")
    live=independent(G)
    assert live==[7] and sd.decide(G,P,pairs=False)["index"] is None
    d=sd.decide(G,P)
    assert d["method"]=="pair" and d["index"]==1
    report("random80",independent_live=live,result=d)

def selectors():
    rng = Random(172)
    masks = set()
    for seed in range(64):
        k=4+seed%3
        B=rng.sample(list(product((0,1),repeat=k)),16)
        n=k+2
        F=[tuple(v if rng.randrange(2) else -v
                 for v in rng.sample(range(1,n+1),rng.randint(1,6)))
           for _ in range(seed%13)]
        if seed==1:
            F=[()]
        live=sorted(j for j,p in enumerate(B)
                    if any(all(any(w[abs(x)-1]==int(x>0) for x in c) for c in F)
                           for w in (p+z for z in product((0,1),repeat=2))))
        G=f.selector_triples(F,B)
        assert all(len(set(map(abs,c)))==3 for c in G)
        assert independent(G)==live
        masks.add(tuple(live))
        H=f.shield(G)
        u=len({abs(x) for c in G for x in c if abs(x)>4})
        assert len(H)==152+115*len(G)+10*u
        assert max(abs(x) for c in H for x in c)==26+9*len(G)+u
        if seed==2:
            assert H==f.into_abstention(F,B)
            assert sd.safe_delete(H,P) is None
            report("end-to-end selector",live=live,clauses=len(H),result="unknown")
    report("selector mask comparison",cases=64,distinct_masks=len(masks))

def stress(all_cases):
    for target in (range(16) if all_cases else (0,)):
        G=f.grid(target)
        d=sd.decide(G,P)
        assert d["index"]!=target and d["method"]=="modular"
        H=f.grid(target,True)
        assert sd.decide(H,P)["index"] is None
        F=f.shield(f.force(target))
        assert len(F)==612 and sd.safe_delete(F,P) is None
        # A separate, deliberately simple recovery. No target passed in.
        D={x for c in F for x in c}
        pure={x for x in D if -x not in D and abs(x)>4}
        assert len(pure)==10
        projected=choice63.project(sd.reduce_cnf(F,pure))
        assert projected["exact"]
        surviving=projected["candidates"]
        assert surviving==[target]
        report("reencoding",target=target,plain_delete=d["index"],
               paired_grid="unknown",shield="unknown",after_pure_projection=surviving)
    assert sd.safe_delete(f.shield(f.force(0)+f.force(15)),P) is None
    report("shielded contradiction",result="unknown")

if __name__=="__main__":
    compare_encodings()
    regressions()
    small()
    graphs()
    selectors()
    stress("--all" in sys.argv)
    report("passed")
