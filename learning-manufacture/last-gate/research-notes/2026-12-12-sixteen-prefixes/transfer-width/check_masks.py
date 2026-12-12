"""Finite implementation checks for Kernel R. Use assertions and Python 3.10+."""
from itertools import product,combinations
import json
from pathlib import Path
import random
import sys
import damage_lists as d
import anchored as e
import unary_masks as u

MASKS = Path(__file__).resolve().parents[1] / "branch-masks"
sys.path.insert(0, str(MASKS))
import union

rng=random.Random(631225)
cube=list(product((1,-1),(2,-2),(3,-3)))


def sat_cnf(cnf,word):
    return not d.missed(cnf,word)


def check_unary_lift():
    # All ternary truth sets, all coordinatewise maps, all target clauses.
    targets=[frozenset(c) for size in range(4) for dom in combinations((1,2,3),size)
             for c in product(*[(i,-i) for i in dom])]
    cases=0
    for m in range(256):
        source={frozenset(c) for i,c in enumerate(cube) if m>>i&1}
        good=[a for a in range(8) if sat_cnf(source,a)]
        known=u.saturation(source,3)
        translated={c:u.lifted(known,[c]) for c in targets}
        for z in range(64):
            maps={i:tuple(d.literal(u.wire(i,b),z) for b in (0,1)) for i in (1,2,3)}
            outputs={sum(maps[i][d.literal(i,a)]<<(i-1) for i in maps) for a in good}
            failures=u.certified(known,targets,maps)
            for c in targets:
                valid=all(sat_cnf([c],b) for b in outputs)
                assert valid==(c not in failures)==sat_cnf(translated[c],z)
                cases+=1
    print(f"Unary lift: {cases:,} clause/map/source checks against all three-bit truth sets.")


def binary():
    for _ in range(500):
        f=[tuple(i*rng.choice((-1,1)) for i in rng.sample(range(1,7),rng.randrange(1,3)))
           for _ in range(rng.randrange(2,19))]
        result=u.binary_solution(f)
        assert any(sat_cnf(f,a) for a in range(64)) == (result is not None)
        if result is not None:
            assert sat_cnf(f,sum(b<<(i-1) for i,b in result.items()))
    print("Binary search: 500 instances checked by enumeration.")


def examples():
    fixture = json.loads(Path(__file__).with_name("hybrid.json").read_text())
    assert fixture == json.loads(json.dumps(u.guard(hybrid=True)[0]))
    for k in (4, 5, 6, 7):
        for swap in (False, True):
            data, _ = u.guard(k, swap, True)
            result = u.orient(**data)
            assert result["orientation"] == 1 - int(swap)
            source, target = u.split(**data)[::(-1 if swap else 1)]
            known = u.saturation(source)
            assert frozenset() not in known
            direction = "from_" + str(int(swap))
            assert not u.certified(known, target, result[direction]["maps"])
            old = union.extended(**data)
            assert old["orientation"] is None
            assert not any(v["inclusion"] for v in old[direction].values())
    print("Hybrid: 8/8 orientations correct without a source refutation.")
    print("Four separate policies on the same hybrid cases: 8/8 abstentions.")
    for name in ("direct", "flip", "blocked", "mixed", "opposite"):
        data = json.loads((MASKS / "examples" / (name + ".json")).read_text())
        assert u.orient(**data)["orientation"] == 1
    print("All five color fixtures oriented correctly by the unary solver.")


def responses():
    count=0
    for n in range(3,8):
        for _ in range(24):
            plant=rng.randrange(1<<n)
            f=[]
            while len(f)<3*n or len(set(abs(l) for c in f for l in c))<n:
                c=tuple(i*rng.choice((-1,1)) for i in rng.sample(range(1,n+1),3))
                if sat_cnf([c],plant):
                    f.append(c)
            weights=[rng.randrange(1,200) for c in f]
            groups=d.classes(f)
            poly=d.score_poly(f,weights)
            v=sum(c*c for c in poly.values())
            assert sum(weights)**2 <= len(poly)*v
            def score(word):
                return sum(weights)-8*sum(weights[i] for i in d.missed(f,word))
            for x in range(1<<n):
                assert score(x)==sum(-c if (a&x).bit_count()&1 else c for a,c in poly.items())
            y=d.cubic_response(poly,n)
            assert score(y)>0 and (32*score(y))**2 >= v
            t=d.parity_response(poly,groups,n)
            assert len(groups)*score(t)>=sum(abs(z) for z in poly.values())>=sum(weights)
            count+=1
    print(f"Weighted responses: {count} planted systems, exact Fourier and gain checks.")


def full_cube():
    # Off-promise case with exactly one false clause per assignment.
    for r in (1,3):
        for k in (5,19,201):
            p=d.damage_list(cube,k,r)
            assert sum(map(sum,p["loads"]))==k
            assert p["w"]*(8*r+1)>=k
    # The complete signed cube attains the pinned 1/9 coefficient at length 9Q.
    sample = e.sample_space((1, 2, 3))
    anchor = d.anchor(cube)
    words = [sum(b << (v-1) for v, b in a.items()) for a in sample] * 8
    words += [anchor] * len(sample)
    loads = [sum(j in d.missed(cube, word) for word in words) for j in range(len(cube))]
    assert all(t == len(sample)*(1 + int(j in d.missed(cube, anchor)))
               for j, t in enumerate(loads))
    print("Complete cube: both counting bounds checked, pinned load 8 at length 72.")


def xor_masks():
    # Enumerate assignments, including invalid ones, and check row-by-row failures.
    f=cube
    alpha=d.anchor(f)
    data,info=u.pin_module(f,alpha)
    source,target=u.split(**data)
    known=u.saturation(source)
    assert frozenset() not in known
    count=0
    for a in range(8):
        j=d.missed(f,a)[0]
        for t in range(len(info["blocks"][j])):
            mask=u.mask_for(f,info,a,{j:t})
            failures=u.certified(known,target,{v:(1,0) for v in mask})
            assert failures=={info["blocks"][j][t]}
            count+=1
    # Satisfiable formula with a nontrivial gated clause.
    toy=json.loads(Path(__file__).with_name("example.json").read_text())
    f=toy["formula"]
    alpha=d.anchor(f)
    data,info=u.pin_module(f,alpha)
    source,target=u.split(**data)
    known=u.saturation(source)
    assert frozenset() not in known and len(info["ys"])>=1
    for a in range(1<<info["n"]):
        bad=d.missed(f,a)
        fault={j:(a+j)%len(info["blocks"][j]) for j in bad}
        mask=u.mask_for(f,info,a,fault)
        failures=u.certified(known,target,{v:(1,0) for v in mask})
        assert failures=={info["blocks"][j][t] for j,t in fault.items()}
        count+=1
    print(f"Pinned XOR masks: {count} completed words, their exact failed target sets checked.")


def signed():
    data=json.loads(Path(__file__).with_name("example.json").read_text())
    f,k=data["formula"],data["k"]
    inst,table,supports,plan=d.signed_transfer(f,k)
    assert [a for a in range(512) if sat_cnf(f,a)]==[19]
    assert len(set(plan["words"]))>1
    s=inst["s"]
    for i,y in enumerate(table):
        x=e.probe(inst,i)
        assert e.bad(inst["rows"],x)=={s+i}
        assert e.evaluate(inst,table,x)==y
        assert y[inst["m"]]==1
        assert e.bad(inst["rows"],y)=={j for j,sup in enumerate(supports) if i+s in sup}
    for _ in range(70):
        x={v:rng.randrange(2) for v in table[0]}
        x[inst["m"]]=0
        y=e.evaluate(inst,table,x)
        defects=e.bad(inst["rows"],x)
        assert all(defects & supports[j] for j in e.bad(inst["rows"],y))
    print("Signed transfer on example.json: K=%s, s=%s, w=%s, %s different assignments." %
          (k,s,plan["w"],len(set(plan["words"]))))
    print("All 201 single defects and 70 additional source words checked.")
    for r in (1,3):
        q=d.damage_list(f,201,r)
        print("Example list r=%s, K=201: maximum error count %s." % (r,q["w"]))

    # Recompile the XOR list using the existing signed compiler.
    q = d.damage_list(f, k, 1, plan["alpha"])
    words = [{v: d.literal(v, word) for v in inst["vs"]} for word in q["words"]]
    other, incidence = e.realize(inst, words)
    assert not any(incidence) and all(not e.bad(inst["rows"], y) for y in other)
    print("Pinned XOR list reused at signed width 0 on example.json.")


def mergers():
    # A Boolean operation is encoded by its full truth table as an integer.
    for k in (1,2,3):
        allbits=(1<<k)-1
        funcs=range(1<<(1<<k))
        admissible=set()
        def val(f,sub):
            return (f>>sub)&1
        # Determine h from f and g on every partition whose first part is empty.
        for f,g in product(funcs,repeat=2):
            hbits=[1-val(f,0)-val(g,allbits ^ s) for s in range(allbits+1)]
            if min(hbits)<0:
                continue
            h=sum(b<<s for s,b in enumerate(hbits))
            if all(val(f,a)+val(g,b)+val(h,allbits^a^b)==1
                   for a in range(allbits+1) for b in range(allbits+1) if not a&b):
                admissible.add((f,g,h))
        one=(1<<(1<<k))-1
        expected={(one,0,0),(0,one,0),(0,0,one)}
        for i in range(k):
            p=sum(((s>>i)&1)<<s for s in range(allbits+1))
            expected.add((p,p,p))
        assert admissible==expected
    print("All coordinate-dependent exact-one mergers at arities 1,2,3 agree with the classification.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_unary_lift()
    binary()
    examples()
    responses()
    full_cube()
    xor_masks()
    signed()
    mergers()
    print("All finite checks passed.")
