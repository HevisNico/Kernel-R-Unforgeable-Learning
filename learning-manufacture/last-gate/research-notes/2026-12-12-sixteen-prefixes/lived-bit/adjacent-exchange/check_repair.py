"""Cross-check the reference-based algorithm and two adverse families."""
from itertools import product
from random import Random
from cell import History
from public import Public, anonymize
from repair import repair, read_anchor
from verify import solutions


def force(p, pins):
    """Propagate forced rails. Return None if a check cannot fire."""
    rows = list(p.rows)
    rows += [(lit if t else -lit,) for lit,t in zip(p.tags,pins)]
    return propagate(rows,set())


def propagate(rows, fixed):
    fixed = set(fixed)
    while True:
        units = set()
        for row in rows:
            if any(l in fixed for l in row):
                continue
            possible = {l for l in row if -l not in fixed}
            if not possible:
                return None
            if len(possible)==1:
                units.update(possible)
        if not units:
            return fixed
        if any(-l in units for l in units):
            return None
        fixed.update(units)


def probe(p, pins):
    """Check all single rails, including those outside the first failed test."""
    fixed = force(p,pins)
    if fixed is None:
        return 'refuted',None
    for v in range(1,p.k+1):
        if v in fixed or -v in fixed:
            continue
        if (propagate(p.rows,fixed|{v}) is None and
            propagate(p.rows,fixed|{-v}) is None):
            return 'refuted',v
    return 'unknown',None


def reference(p):
    # In the compiled gadget the zero marker forces all input rails and all gates.
    fixed = force(p,(0,))
    assert fixed is not None and len(fixed)==p.k
    a = {abs(l):int(l>0) for l in fixed}
    order,trace = p.recover(a)
    assert trace[-len(p.tags)]==0
    return order


def crosscheck():
    rng = Random(8912)
    checks=0
    for n in range(1,6):
        formulas = [[],[()],[(1,),(-1,)],[(1,)],[(1,-1)]]
        for _ in range(15):
            formulas.append([tuple(rng.choice((-1,1))*rng.randint(1,n)
                                   for _ in range(rng.randint(1,3))) for _ in range(rng.randint(1,8))])
        for F in formulas:
            p = Public(anonymize(History(n,F,(1,)),seed=rng.getrandbits(30)))
            good = solutions(n,F)
            ref = reference(p)
            for pins in [(1,),(1,0),(1,1),(0,1)]:
                ok = bool(pins[0] and any((1,x[0])[:len(pins)]==pins for x in good))
                for pure in [False,True]:
                    found,stats = repair(p,ref,pins,pure)
                    assert (found is not None)==ok
                    if ok:
                        assert read_anchor(p,found)
                    checks+=1
                if probe(p,pins)[0]=='refuted':
                    assert not ok
    print(f'Repair | {checks} decisions against source truth tables, each positive order replayed.')


def adverse(t):
    u,v=2*t+1,2*t+2
    rows=[(a,b) for i in range(1,u,2) for a,b in [(i,i+1),(-i,-i-1)]]
    rows.extend((p*u,q*v) for p,q in product((1,-1),repeat=2))
    rows.extend((-i,-j,-u) for i in range(1,u,2) for j in range(i+2,u,2))
    return v,rows


def cases():
    F = [(i,5*a,6*b) for i in range(1,5) for a,b in product((-1,1),repeat=2)]
    p=Public(anonymize(History(6,F)))
    h,stats=repair(p,reference(p),(1,))
    assert h and read_anchor(p,h)
    print('PR 63 | active order found from the supplied reference:',stats)
    n=48
    F=[(i,j)for i in range(1,n+1) for j in range(i+1,n+1)]
    p=Public(anonymize(History(n,F)))
    h,stats=repair(p,reference(p),(1,))
    assert h and read_anchor(p,h) and stats['nodes']==1
    print(f'All positive pairs, n = {n} | active order found without branching.')
    for t in (2,4,6,8,10):
        n,F=adverse(t)
        p=Public(anonymize(History(n,F),shuffle_tests=False))
        ref=reference(p)
        h,stats=repair(p,ref,(1,))
        assert not h and stats['nodes']==2**(t+2)-1
        status,v=probe(p,(1,))
        assert status=='refuted' and v
        print(f'Connected control | t = {t}, repair nodes = {stats["nodes"]}, two-sided probe = {status}.')
    # A probe that finds no contradiction must report uncertainty.
    for n in [3,4,5]:
        F=[tuple(s*i for i,s in enumerate(signs,1)) for signs in product((1,-1),repeat=n)]
        assert not solutions(n,F)
        p=Public(anonymize(History(n,F)))
        status,_=probe(p,(1,))
        assert status=='unknown'
        assert repair(p,reference(p),(1,))[0] is None
        print(f'All {2**n} signs on {n} variables | probe abstains on UNSAT, exact repair rejects.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    crosscheck()
    cases()
    print('All repair checks passed.')
