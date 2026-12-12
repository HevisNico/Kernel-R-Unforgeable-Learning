"""Independent finite checks. Run with Python 3.10+ and assertions on."""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
import random
import sys

import general_width as tw
from anchored import (at_threshold, bad, compile_formula, evaluate, extend_block,
                      lit, probe, realize, sample_space, true)
from general_width import (affine_closure, decode_injective, evaluate_general,
                           general_table, injective, points)

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from transfer_families import build, split, defects, cubic
from transfer import transfer, screen

rng = random.Random(631225)
clauses = list(product((1, -1), (2, -2), (3, -3)))
guard = [(-1, 2, 3), (1, 4, 5), (4, 6, 7), (5, 6, 7)]


def four_rows():
    live = [x for x in points(range(1, 8)) if not bad(guard, x)]
    assert {x[1] for x in live} == {1}
    assert max(Counter(abs(l) for r in guard for l in r).values()) == 2
    for m in (0, 1):
        p = {1:m, 2:0, 3:0} if m == 0 else {1:m, 4:0, 5:0}
        for row in guard:
            fixed = sum(lit(l,p) for l in row if abs(l) in p)
            free = sum(abs(l) not in p for l in row)
            assert (not free and fixed == 1) or (free >= 2 and fixed == 0)
        def reset(q):
            return q[1] != m and all(
                sum(lit(l,q)-lit(l,p) for l in r if abs(l) in p) == 0 for r in guard)
        assert not any(reset(q) for q in points(p))
    print("Four-row obstruction: degree 2, live bit 1, no reset in either direction.")


def local():
    total = 0
    for d, f in [(3, [clauses[0]]), (4, clauses)]:
        inst = compile_formula(f, k=3)
        block = next(b for b in inst["blocks"] if b[-1] == d)
        c, gate, aux, start, size = block
        rows = inst["rows"][start:start+d]
        for x in points((1, 2, 3)):
            x[inst["m"]] = 1
            all_bad = [bad(rows, {**x, **a}) for a in points(list(aux)+([gate] if gate else []))]
            assert (set() in all_bad) == true(c, x)
            total += len(all_bad)
            if not true(c, x):
                for i in range(d):
                    assert {i} in all_bad
                    w = dict(x)
                    extend_block(block, w, 1, i)
                    assert bad(rows, w) == {i}
    print(f"Clause blocks: {total} local target assignments, all single faults realized.")


def lists():
    cnt = 0
    for n in range(3, 13):
        pool = sample_space(range(1,n+1))
        for tr in combinations(range(1,n+1),3):
            assert set(Counter(tuple(x[v] for v in tr) for x in pool).values()) == {len(pool)//8}
    for mask in range(1,256):
        f = [c for j, c in enumerate(clauses) if mask >> j & 1]
        inst = compile_formula(f, k=5)
        rows, s = inst["rows"], inst["s"]
        assert s*8 <= 25*len(f)
        words = [rng.choice(inst["space"]) for _ in range(5)]
        table, supports = realize(inst, words)
        assert max(map(len, supports)) == max(
            (sum(not true(c, a) for a in words)+d-1)//d for c, _, _, _, d in inst["blocks"])
        for i in range(5):
            x = probe(inst, i)
            assert bad(rows, x) == {s+i}
            y = evaluate(inst, table, x)
            assert y[inst["m"]] == 1
            assert bad(rows, y) == {j for j, a in enumerate(supports) if s+i in a}
            cnt += 1
        for bits in points(inst["cycle"]):
            x = {**probe(inst, 0), **bits}
            faults = bad(rows,x)
            assert all(faults & supports[j] for j in bad(rows,evaluate(inst,table,x)))
    print(f"List formula: 255 clause sets, {cnt} probes, all 8160 length-five cycle inputs.")


def boundary():
    cases = [clauses, clauses[:-1] + [clauses[0]]]
    for n in (4, 7, 9):
        for _ in range(2):
            cases.append([tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),3))
                          for _ in range(3*n)])
    for ix, f in enumerate(cases):
        inst = compile_formula(f)
        table, supports = at_threshold(inst)
        k, s, rows = inst["k"], inst["s"], inst["rows"]
        assert 8*s <= 25*len(f)
        w = max(map(len, supports))
        assert w <= (k+24)//25 and 25*w <= len(rows)
        if ix == 0:
            assert s == 25 and k == 201 and w == 9
            assert all(len(bad(rows,y)) == 1 for y in table)
        if ix == 1:
            assert s == 24 and k == 201 and w == 8
        target_faults = [set() for _ in rows]
        for i, y in enumerate(table):
            assert y[inst["m"]] == 1
            for j in bad(rows, y):
                target_faults[j].add(s+i)
        assert target_faults == supports
    print("Threshold: 8 instances, all fixed supports reconstructed from outputs.")
    print("Complete signed cube (off promise): K=201, s=25, optimal w=9.")
    print("Satisfiable example: K=201, s=24, constructed w=8, constant optimum 0.")


def injectivity():
    total = count = 0
    for k in (3,5,7,9,11):
        v = list(range(2,k+2))
        pairs = [(k+2+2*j,k+3+2*j) for j in range(k)]
        rows = [(1,v[i],v[(i+1)%k]) for i in range(k)] + [(1,*p) for p in pairs]
        seen = set()
        for i, ori in product(range(k), range(2)):
            for bits in product(range(2),repeat=k):
                x = {1:0, **{v[(i+1+t)%k]:ori^(t&1) for t in range(k)}}
                for (p,q), b in zip(pairs,bits):
                    x[p],x[q] = b,1-b
                assert bad(rows,x) == {i}
                y,sup = injective(k,x)
                assert max(map(len,sup)) == (k+5)//3 and y[1] == 1
                assert all(i in sup[j] for j in bad(rows,y))
                assert decode_injective(k,y) == x
                seen.add(tuple(y.values()))
                total += 1
        assert len(seen) == k * (1 << (k+1))
        if k <= 5:
            for a in points(range(2, 3*k+2)):
                x = {1:0, **a}
                y,sup = injective(k,x)
                faults = bad(rows,x)
                assert y[1]==1 and all(faults & sup[j] for j in bad(rows,y))
                count += 1
    print(f"Injectivity: {total} distinct images within their instances, K=3,5,7,9,11.")
    print(f"All {count} source words checked for support validity at K=3,5.")


def general():
    total = checks = 0
    for _ in range(90):
        n = rng.randint(4,8)
        variables = list(range(1,n+1))
        planted = {v: rng.randrange(2) for v in variables}
        mark = 1 if planted[1] else -1
        rows = []
        for j in range(rng.randint(1,11)):
            a,b,c = rng.sample(variables,3)
            rows.append(tuple(v if planted[v]==int(v==a) else -v for v in (a,b,c)))
        rows += [(mark,n+1,n+2),(n+1,n+3,n+4),(n+3,n+4,n+5),(n+4,n+5,n+6)]
        # Separate odd cycle with mark and two fresh vertices beyond the previous block.
        rows += [(mark,n+7,n+8),(mark,n+8,n+9),(mark,n+9,n+7)]
        forms = affine_closure(rows,mark)
        free = 0
        for a,b in forms.values():
            free |= a
        basis = [1<<j for j in range(free.bit_length()) if (free>>j)&1]
        seeds = [sum(b*v for b,v in zip(basis,values)) for values in product(range(2),repeat=len(basis))]
        samples = [{v: ((a & t).bit_count() & 1) ^ b for v,(a,b) in forms.items()} for t in seeds]
        for j,r in enumerate(rows):
            losses = sum(bool(bad([r],x)) for x in samples)
            assert all(lit(mark,x)==1 and sum(lit(l,x) for l in r)%2 for x in samples)
            assert 4*losses <= len(samples)
            assert 4*losses == tw._four_prob(r,forms,free,0)*len(samples)
            checks += 1
        table, sup, h = general_table(rows,mark)
        m = len(rows)
        potential = sum((h+1)**len(s) * h**(m-len(s)) for s in sup)
        assert potential*4**m <= m*(4*h+1)**m
        for i,y in enumerate(table):
            assert lit(mark,y) == 1
            assert bad(rows,y) == {j for j,s in enumerate(sup) if i in s}
        run, boundaries, radii = tw.ball_constructor(rows,mark)
        assert max(map(len,boundaries)) <= 1+(m+radii-1)//radii
        for j in range(20):
            x = {v:rng.randrange(2) for v in forms}
            x[1] = int(mark<0)
            y = evaluate_general(rows,table,x)
            faults = bad(rows,x)
            assert faults and all(faults & sup[j] for j in bad(rows,y))
            local_word = run(x)
            assert lit(mark,local_word) and all(faults & boundaries[j] for j in bad(rows,local_word))
            total += 1
    print(f"General and ball constructions: 90 systems, {checks} exact affine row checks, {total} source words.")



def bounded_checks():
    total = cnt = 0
    for f in [clauses, clauses[:-1], [clauses[0]]]:
        for k in (3, 5, 11, 33):
            inst = compile_formula(f, k=k)
            lim = tw.bounded(inst)
            r = lim["rows"]
            n = len(r)
            m = inst["m"]
            assert max(Counter(abs(l) for row in r for l in row).values()) <= 3
            assert n <= 25 * len(inst["rows"])
            for i in range(k):
                assert bad(r,tw.lift(lim,probe(inst,i))) == {inst["s"]+i}
                cnt += 1
            counts = Counter()
            for i in range(n):
                y = tw.cut_word(lim,i)
                faults = bad(r,y)
                assert y[m] == 1 and len(faults & set(range(len(inst["rows"])))) == 1
                assert inst["s"]+i%k in faults
                counts.update(faults)
                total += 1
            t = min(k,lim["depth"][m])
            assert max(counts.values()) <= (n+t-1)//t
            if len(f) < 8:
                a = next(a for a in inst["space"] if all(true(c,a) for c in f))
                y = realize(inst,[a]*k)[0][0]
                assert not bad(r,tw.lift(lim,y))
    print(f"Bounded occurrences: 12 systems, {cnt} probes, {total} cut words.")


def physical():
    inst = compile_formula(clauses, k=17)
    lim = tw.bounded(inst)
    rows, roots, labels = cubic(lim["rows"], 63)
    assert len(rows) <= 21*len(lim["rows"])
    assert set(Counter(v for r in rows for v in r).values()) == {3}
    seen = set()
    for i in range(inst["k"]):
        x = tw.lift(lim,probe(inst,i))
        z = {v:lit(l,x) for v,l in labels.items()}
        assert z[roots[inst["m"]]] == 0
        defects = {j for j,r in enumerate(rows) if sum(z[v] for v in r)!=1}
        assert len(defects)==3 and not seen.intersection(defects)
        seen.update(defects)
    print(f"Physical lift: {len(rows)} rows, {len(labels)} columns, 17 disjoint defect triples.")


def cross_check():
    physical()
    for mask in range(256):
        f = [c for j, c in enumerate(clauses) if mask >> j & 1]
        target = build(f,3,True)
        rows, _, s, parts = target
        v, d, w = parts
        x = dict.fromkeys(range(1, max(w)+1),0)
        x[1] = x[3] = 1
        for a in d:
            x[a] = 1
        assert not defects(rows,x)
        for instance in (rows, split(rows)):
            result, _ = transfer(instance, 1, 0, limit=None)
            assert result == ("transfer" if mask != 255 else "no_reset")
        shifted, _ = transfer(build(f,3,False)[0], 1, 0, limit=None)
        assert shifted == ("transfer" if mask != 255 else "no_reset")
    assert all(transfer(guard, 1, m, limit=None)[0] == "no_reset" for m in (0,1))
    rr, roots, _ = cubic(guard)
    assert screen(rr, [roots[1]]) == [None]
    print("Branch transfer cross-check: 256 easy target witnesses, all reset decisions, four-row abstention.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    four_rows()
    local()
    lists()
    boundary()
    injectivity()
    general()
    bounded_checks()
    cross_check()
    print("All checks passed.")
