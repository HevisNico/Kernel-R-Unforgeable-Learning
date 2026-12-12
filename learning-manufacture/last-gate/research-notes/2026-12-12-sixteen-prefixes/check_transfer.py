"""Run python3 -B check_transfer.py without -O. Standard library only."""
from collections import Counter
from itertools import product, combinations
import json
from pathlib import Path
import random
from functools import lru_cache
import sys
from transfer import (value, perfect, propagation, transfer, verify, projected, screen, contract)
from transfer_families import build, probe, defects, cubic, split, extract, cycle_pairs, optimal, solve_target

rng = random.Random(51283)


def points(vs):
    keys = sorted(vs)
    for values in product((0,1), repeat=len(keys)):
        yield dict(zip(keys, values))


def sat(F):
    return any(all(any(value(l,x) for l in clause) for clause in F)
               for x in points({abs(l) for c in F for l in c}))


def matching():
    for n in range(0, 16, 2):
        for _ in range(250):
            graph = [set() for i in range(n)]
            p = rng.random()
            for a,b in combinations(range(n),2):
                if rng.random() < p:
                    graph[a].add(b)
                    graph[b].add(a)
            @lru_cache(None)
            def dp(S):
                if not S:
                    return True
                a = min(S)
                return any(dp(S-{a,b}) for b in graph[a] & S)
            mate = perfect(graph)
            assert (mate is not None) == dp(frozenset(range(n)))
            if mate is not None:
                assert all(a in graph[b] and mate[b]==a for a,b in enumerate(mate))
    print("Matching checked against exhaustive recursion on 2,000 graphs.")


def systems():
    count = Counter()
    for _ in range(1500):
        rows = [tuple(rng.choice((-1,1))*a for a in rng.sample(range(1,8),3))
                for i in range(rng.randint(1,9))]
        for source in (0,1):
            fixed = propagation(rows, {1:source})
            kind, cert = transfer(rows, 1, source, limit=None)
            count[kind] += 1
            if fixed is None:
                assert kind=='refuted'
                continue
            eqs = projected(rows, fixed)
            possible = any(y[1]!=source and all(sum(value(a,y) for a in l)==b
                           for l,b in eqs) for y in points(fixed))
            assert (kind=='transfer')==possible
            fast, _ = transfer(rows, 1, source)
            assert fast in (kind, 'abstain')
            if possible:
                assert verify(rows, 1, source, cert)
                for x in points(range(1,8)):
                    if x[1]==source and not defects(rows,x):
                        assert not defects(rows,{**x,**cert})
                        count['non_vacuum'] += 1
    print("Rewrites checked by enumeration in 3,000 directions.",dict(count))


def checks():
    # Each of the four free variables occurs twice on this square.
    square = [(-1,2,3),(-1,3,4),(-1,4,5),(-1,5,2)]
    assert transfer(square,1,0)[0]=='transfer'
    # Both marks extend. A reverse rewrite would have to change free variables.
    assert transfer(square,1,1)[0]=='no_reset'
    # Both directions fail although the mark is forced to one.
    guard = [(-1,2,3),(2,4,5),(2,5,6),(2,4,6),(1,7,8)]
    assert {x[1] for x in points(range(1,9)) if not defects(guard,x)}=={1}
    assert [transfer(guard,1,b)[0] for b in (0,1)]==['no_reset','no_reset']
    rr, roots, _ = cubic(guard)
    assert screen(rr,[roots[1]]) == [None]
    # The residual degree-two test determines the promised mark here.
    promised = square + [(2,6,7),(2,7,8),(2,6,8)]
    assert {x[1] for x in points(range(1,9)) if not defects(promised,x)} == {1}
    assert screen(*public(promised))==[1]
    print("Orientation, both values feasible, and the five-row counterexample checked.")


def public(rows):
    rr, roots, _ = cubic(rows)
    return rr,[roots[1]]


def reductions():
    clauses = list(product(*[(i,-i) for i in (1,2,3)]))
    yes = 0
    for mask in range(256):
        F = [c for i,c in enumerate(clauses) if (mask>>i)&1]
        answer = sat(F)
        yes += answer
        rows, _, _, _ = build(F,5,True)
        for inst in (rows, split(rows)):
            if inst is not rows:
                assert max(Counter(abs(l) for r in inst for l in r).values())<=3
            mode, _ = transfer(inst,1,0,limit=None)
            assert mode == ('transfer' if answer else 'no_reset')
        if mask in (1, 129, 254, 255):
            rr, roots, _ = cubic(split(rows), mask)
            core,lab=contract(rr)
            assert max(Counter(v for r in rr for v in r).values())==3
            assert transfer(core,lab[roots[1]],0,limit=None)[0] == (
                'transfer' if answer else 'no_reset')
    print("Decision reduction on 256 formulas before and after splitting,",yes,"satisfiable.")
    for F in (clauses, clauses[:-1]):
        k = 101
        rows, pos, s, parts = build(F,k)
        masks = []
        for i in range(k):
            bad = defects(rows,probe(parts,i))
            assert bad=={s+k+i}
            masks.append(bad)
        assert len(set.union(*masks))==k
        rr,roots,labels = cubic(rows,3)
        seen = set()
        for i in range(k):
            x = probe(parts,i)
            bad = defects(rr,{v:value(l,x) for v,l in labels.items()})
            assert len(bad)==3 and not seen.intersection(bad)
            seen.update(bad)
        good = next((x for x in points([1,2,3]) if all(
            any(value(a,x) for a in c) for c in F)),None)
        def T(x):
            if good is None:
                return {}
            return solve_target(F,k,good)
        # A constant circuit works for the satisfiable formula.
        assert (extract(F,k,T) is not None)==(good is not None)
    print("Probes checked on 202 isolated logical defects and 202 disjoint physical groups.")


def sharp():
    count = 0
    for k in (3,5,7,9,11):
        rows,pairs = cycle_pairs(k)
        for w in range(k+1):
            worst = 0
            for i in range(k):
                x = {1:0, **{2+(i+1+t)%k:t%2 for t in range(k)}}
                for a,b in pairs:
                    x[a],x[b]=1,0
                assert defects(rows,x)=={i}
                y,s=optimal(k,w,x)
                assert y[1]==1 and all(i in s[j] for j in defects(rows,y))
                worst=max(worst,sum(x[a]!=y[a] or x[b]!=y[b] for a,b in pairs))
            assert worst==k-w
    k=3
    rows,pairs=cycle_pairs(k)
    for w in range(k+1):
        for xx in points(range(2,3*k+2)):
            x={1:0,**xx}
            y,s=optimal(k,w,x)
            bad=defects(rows,x)
            assert y[1]==1 and max(map(len,s))==w
            assert all(s[j]&bad for j in defects(rows,y))
            assert sum(x[a]!=y[a] or x[b]!=y[b] for a,b in pairs)<=k-w
            count+=1
    print("Bound R+w checked on 40 pairs (K,w) and",count,"exhaustive tests for K=3.")


def fixture(name, rows, marks, expected):
    path = Path(__file__).with_name(f"transfer-{name}.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data == {"rows": [list(r) for r in rows], "marks": marks}
    assert screen(data["rows"], data["marks"]) == expected


def interface_checks():
    square = [(-1,2,3),(-1,3,4),(-1,4,5),(-1,5,2)]
    promised = square + [(2,6,7),(2,7,8),(2,6,8)]
    guard = [(-1,2,3),(2,4,5),(2,5,6),(2,4,6),(1,7,8)]
    fixture("example", *public(promised), [1])
    fixture("counterexample", *public(guard), [None])
    # A signed mark reverses the requested source and target bits.
    kind, cert = transfer(square, -1, 1)
    assert kind == "transfer" and verify(square, -1, 1, cert)
    assert not verify(square, -1, 1, {**cert, 1: 0})
    assert not verify(square, -1, 1, cert, keep=[1])
    assert transfer(square, 1, 0, keep=[-1])[0] == "no_reset"
    assert transfer([(1, -1, 2)], 1, 0)[0] == "unsupported"
    # The remaining three equations share one variable of degree three.
    star = [(-1, 2, i) for i in (3, 4, 5)]
    assert transfer(star, 1, 0)[0] == "abstain"
    kind, cert = transfer(star, 1, 0, limit=1)
    assert kind == "transfer" and verify(star, 1, 0, cert)
    print("Both small fixtures, signed marks, certificate rejection and search limits checked.")


def repository():
    import affine_join as a
    import zero_three as z
    r, m, _ = z.padded_control()
    assert screen(r,m)==[1]*4
    for index in range(16):
        for gen,args in [(a.harder_blocks,(2,)),(a.parity_graph,(8,)),
                         (a.cycles,(3,)),(a.pigeon_graph,(4,)),(a.old_control,())]:
            r,m=gen(*args,index=index,seed=178+index)
            assert screen(r,m)==[(index>>j)&1 for j in range(4)]
    r,m=a.harder_blocks(2,index=11,seed=77)
    fixture("blocks-9569", r, m, [1, 1, 0, 1])
    assert a.screen(r,m,depth=0)['result']=='abstain'
    print("PR 63 checked on 396 columns and 80 cases including 16 joins of two 11-vertex blocks.")
    print("Depth-zero test on",len({v for row in r for v in row}),
          "columns abstained. Transfer returned",screen(r,m))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    matching()
    systems()
    checks()
    reductions()
    sharp()
    interface_checks()
    if '--repo' in sys.argv:
        repository()
