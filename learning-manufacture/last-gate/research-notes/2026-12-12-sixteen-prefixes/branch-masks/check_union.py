"""Check the damage and mask examples using Python 3.10+ with assertions enabled."""
from collections import Counter
from itertools import combinations, product
import random
import union as u
from families import guards, reduction, triangles
import damage as lin

rng = random.Random(72831)


def bits(n):
    return product((0,1),repeat=n)


def assignments(n):
    for x in bits(n):
        yield {j+1 for j,t in enumerate(x) if t}


def holds(row, a):
    return any((abs(x) in a)==(x>0) for x in row)


def sat(rows, a):
    return all(holds(r,a) for r in rows)


def test_raw():
    n=3
    all_supports=[s for k in range(1,4) for s in combinations(range(1,4),k)]
    ctr=Counter()
    for sub in assignments(len(all_supports)):
        rows=[all_supports[j-1] for j in sub]
        for positive in assignments(n):
            clauses=[tuple(x if x in positive else -x for x in r) for r in rows]
            for extra in [[],[(4,),(-4,1)],[(4,2),(-4,-2)],[(1,2),(-1,3)]]:
                F=clauses+extra
                families=u.branches(F,4)
                forms=families[0]+families[1]
                image={frozenset(j for j,r in enumerate(forms) if not holds(r,x))
                       for x in assignments(n)}
                oracle=all(a|b in image for a,b in product(image,repeat=2))
                assert oracle==u.raw_union(F,4)['stable']
                ctr[oracle]+=1
    print('Raw OR closure against the full image',dict(ctr))


def test_tables():
    stats=Counter()
    for m in range(256):
        order=list(bits(3))
        allowed={s for i,s in enumerate(order) if m>>i&1}
        tabs=[((1,2,3),allowed)]
        clauses=u.forbidden(tabs)
        for a in assignments(3):
            assert u.valid(tabs,a)==sat(clauses,a)
        gauges=[]
        for g in assignments(3):
            tv={frozenset({i for i,b in enumerate(s,1) if b}^g) for s in allowed}
            if all(a|b in tv for a,b in product(tv,repeat=2)):
                gauges.append(g)
        found=u.gauge(clauses)
        assert (found in gauges if gauges else found is None)
        if found is not None:
            sol=u.prune(tabs,found)
            assert (sol is not None)==bool(allowed)
            if sol is not None:
                assert u.valid(tabs,sol)
    for _ in range(1200):
        tabs=[]
        for _ in range(rng.randint(1,8)):
            k=rng.randint(1,3)
            dom=tuple(sorted(rng.sample(range(1,6),k)))
            tabs.append((dom,{s for s in bits(k) if rng.random()<0.72}))
        first=next((x for x in assignments(5) if u.valid(tabs,x)),None)
        method,guess=u.search(tabs)
        if guess is not None:
            assert u.valid(tabs,guess)
        elif method!='unknown':
            assert first is None
        stats[method]+=1
    print('All 256 ternary tables and 1,200 table systems',dict(stats))


def full_resolve(source,w):
    # Reference implementation without subsumption.
    cp=set(source)
    while True:
        prev=len(cp)
        for a,b in combinations(list(cp),2):
            for l in a:
                if -l in b:
                    c=u.normalize((set(a)-{l})|(set(b)-{-l}))
                    if c is not None and len(c)<=w:
                        cp.add(c)
        if len(cp)==prev or () in cp:
            return cp


def test_random():
    cnt=Counter()
    for trial in range(520):
        n=rng.randint(2,6)
        clauses=[tuple(j*rng.choice([1,-1]) for j in rng.sample(range(1,n+1),rng.randint(1,min(3,n))))
                 for _ in range(rng.randint(1,15))]
        sides=u.branches(clauses,n)
        report=u.compare(clauses,n)
        ext=u.extended(clauses,n)
        live=[{frozenset(a) for a in assignments(n-1) if sat(s,a)} for s in sides]
        for b in (0,1):
            r=report['from_'+str(b)]
            for policy,entry in ext['from_'+str(b)].items():
                if policy=='pure':
                    if entry['inclusion']:
                        P=entry['signed_values']
                        for a in live[b]:
                            assert ((a-{abs(l) for l in P}) | {l for l in P if l>0}) in live[1-b]
                    continue
                if entry['mask'] is None:
                    continue
                mask=set(entry['mask'])
                for a in live[b]:
                    image={'xor':a^mask,'one':a|mask,'zero':a-mask}[policy]
                    assert image in live[1-b]
            if trial<100:
                naive=full_resolve(sides[b],3)
                found=u.closure(sides[b],3)
                assert all(u.subsumed(c,naive) for c in found)
                assert all(u.subsumed(c,found) for c in naive)
            if r['refutation']:
                assert not live[b]
            elif r['inclusion']:
                assert all((a^frozenset(r['mask'])) in live[1-b] for a in live[b])
                cnt['nonempty_transfers']+=bool(live[b])
        if bool(live[0])!=bool(live[1]):
            for result in (lin.compare(clauses, n), ext):
                assert result["orientation"] is None or live[result["orientation"]]
            cnt['promised']+=1
            if report['orientation'] is not None:
                assert live[report['orientation']]
                cnt['correct_answers']+=1
    print('Transfers checked exhaustively on 520 random CNFs',dict(cnt))


def test_examples():
    for obj,old,ans in zip(triangles(),(1,None,None),(1,1,0)):
        a=lin.compare(**obj)
        assert a['orientation']==old
        r=u.compare(**obj)
        assert r['orientation']==ans and r['from_'+str(1-ans)]['refutation']
        print('Triangles, rank and resolution',old,ans,'by refutation')
    count=0
    for k in [4,5,6,7,8]:
        for version in ('direct','flip','blocked'):
            for swap in [False,True]:
                source=int(swap)
                obj,groups=guards(k,version,swap)
                a=lin.compare(**obj)
                assert a['orientation'] is None and not any(a['linear_refutations'])
                r=u.compare(**obj)
                d=r['from_'+str(source)]
                assert not any(r['from_'+str(i)]['refutation'] for i in [0,1])
                assert r['orientation']==(None if version=='blocked' else 1-source)
                if version=='direct':
                    assert d['mask']==[]
                if version=='flip':
                    assert set(d['mask'])=={g[3] for g in groups}
                if version=='blocked':
                    assert d['method'].startswith('impossible')
                # Explicit witness on the feasible side.
                live={g[0] for g in groups}
                if not swap: live.add(1)
                assert sat(obj['clauses'],live)
                if k==4 and not swap:
                    print('k=4',version, d['method'],d['mask'],'orientation',r['orientation'])
                count+=1
    print(count,'escape instances, both directions and five sizes.')


def test_extended():
    for k in (4,5,6,7,8):
        for swap in (False,True):
            for variant in ('blocked','mixed'):
                obj,groups=guards(k,variant,swap)
                ext=u.extended(**obj)
                results=ext['from_'+str(int(swap))]
                if variant=='blocked':
                    assert ext['orientation']==1-int(swap)
                    assert results['one']['inclusion'] and not results['xor']['inclusion']
                else:
                    assert ext['orientation']==1-int(swap)
                    assert all(results[p]['method'].startswith('impossible') for p in ('xor','one','zero'))
                    assert results['pure']['inclusion']
                    # The larger family allows an independent constant for each bit.
                    sides=u.branches(**obj)
                    constants={group[2]: int(i%2==0) for i,group in enumerate(groups)}
                    for clause in sides[1-int(swap)]:
                        assert (clause in sides[int(swap)] or
                                any(abs(l) in constants and constants[abs(l)]==(l>0)
                                    for l in clause))
    print('Setting bits to one solves 10 blocked cases. Only pure literals solve the 10 mixed cases among the four policies.')


def test_opposite():
    for k in (4,5,6,7,8):
        for swap in (False,True):
            obj,G=guards(k,'opposite',swap)
            assert lin.compare(**obj)['orientation'] is None
            result=u.extended(**obj)
            assert result['orientation']==1-int(swap)
            before=result['from_'+str(int(swap))]
            assert not any(result['from_'+str(j)]['xor']['refutation'] for j in (0,1))
            assert all(not before[p]['inclusion'] for p in ('one','zero','pure'))
            s=set(before['xor']['mask'])
            assert len(s)==k+1 and all((z in s)!=(c in s) for d,z,b,c,x,y in G)
            witness={v for d,z,b,c,x,y in G for v in (d,c)}
            if not swap: witness.add(1)
            assert sat(obj['clauses'],witness)
    print("Opposite pairs, ten checks. Only XOR succeeds among the four policies, with k+1 flips.")


def test_reduction():
    all_clauses=list(product((1,-1),(2,-2),(3,-3)))
    stats=Counter()
    for mask in [0,1,7,15,31,63,127,254,255]+rng.sample(range(256),15):
        F=[c for i,c in enumerate(all_clauses) if mask>>i&1]
        obj,(g,r,t,ren,ys),groups=reduction(F)
        # The target has a witness with g=t=1 for every F.
        assert sat(obj['clauses'],{1,g,t}|{G[0] for G in groups})
        source,target=u.branches(**obj)
        known=u.closure(source,3)
        assert () not in known
        tabs=u.tables(target,known)
        # The inner tables are independent of the coloring.
        module=set([g,r,t,*ren.values(),*ys])
        inner=[(dom,A) for dom,A in tabs if set(dom)<=module]
        assert all(not (set(dom)&module) or set(dom)<=module for dom,A in tabs)
        assert u.valid([(dom,A) for dom,A in tabs if not set(dom)&module],set())
        for a in assignments(3):
            flipped={r}|{ren[v] for v in a if v in ren}
            flipped.update(y for c,y in zip(F,ys) if not holds(c[:1],a))
            assert sat(F,a)==u.valid(tabs,flipped)
        actual=any(sat(F,a) for a in assignments(3))
        sol=any(u.valid(inner,{i for i,b in zip(sorted(module),s) if b})
                for s in bits(len(module)))
        assert sol==actual
        how,q=u.search(tabs)
        if q is not None:
            assert actual and u.valid(tabs,q)
        if how.startswith('impossible'):
            assert not actual
        stats[actual]+=1
    print('SAT reduction with exhaustive module mask checks',dict(stats))


def test_boundaries():
    for mark in (0, -1, True):
        try:
            u.compare([], mark)
        except ValueError:
            continue
        raise AssertionError("Invalid mark accepted")
    for rows in ([], [()], [(1,), (-1,)], [(1, -1, 2)]):
        assert u.compare(rows, 1)["orientation"] is None
    for b in (0, 1):
        mark = 101
        rows = [(mark if b else -mark,), (2, 2, -2)]
        assert u.compare(rows, mark)["orientation"] == b
        assert lin.compare(rows, mark)["orientation"] == b
        assert u.raw_union(rows, mark)["stable"]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    test_boundaries()
    test_raw()
    test_tables()
    test_random()
    test_examples()
    test_extended()
    test_opposite()
    test_reduction()
