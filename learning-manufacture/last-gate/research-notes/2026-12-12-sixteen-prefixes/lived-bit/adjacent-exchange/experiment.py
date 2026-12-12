"""Public-only decoding checks for the timing experiment. Python 3.10+."""
import json
from dataclasses import asdict
from itertools import product
from pathlib import Path
from random import Random
from cell import History
from public import Public, Blocks, anonymize
from verify import solutions


def prove(p, pins):
    count, a, peak = p.count(pins)
    if count:
        order, trace = p.recover(a)
        assert trace[-len(p.tags):][:len(pins)] == pins
        assert len(set(map(tuple,order))) == len(order)
        return count, peak, tuple(map(tuple,order))
    assert a is None
    return count, peak, None


def example():
    F = [(i,5*a,6*b) for i in range(1,5) for a,b in product((-1,1),repeat=2)]
    model = History(6,F,(1,2,3,4))
    b = anonymize(model)
    path = Path(__file__).with_name('public-example.json')
    raw = json.loads(path.read_text())
    assert raw == json.loads(json.dumps(asdict(b)))
    for reverse in [False,True]:
        p = Public(Blocks(**raw))
        patterns = [prove(p,(1,*x)) for x in product((0,1),repeat=4)]
        counts = [c for c,w,h in patterns]
        print('D before C' if reverse else 'C before D',
              '| components',p.k,'| peak neighbours',max(w for _,w,_ in patterns),'| counts',counts)
        assert counts == ([4]*16 if reverse else [0]*15+[4])
        assert prove(p,(0,))[0] == 1
        assert prove(p,())[0] == 1 + sum(counts)
        raw['clock'].reverse()

    # With all six readouts, explicitly recover all four active orders.
    full = Public(anonymize(History(6,F,range(1,7))))
    results = [prove(full,(1,1,1,1,1,*x)) for x in product((0,1),repeat=2)]
    assert all(c==1 for c,_,_ in results)
    assert len({h for _,_,h in results})==4
    print('All four active schedules recovered and replayed with six variable readouts.')

    # For just one readout flag, enumerate all active orders via component pins.
    alone = Public(anonymize(History(6,F)))
    witnesses = []
    def visit(idx):
        count, a, peak = alone.count((1,))
        if count==0:
            return
        if count==1:
            order,trace=alone.recover(a)
            assert trace[-1]==1
            witnesses.append((order,trace))
            return
        assert idx<=alone.k
        for sign in (-1,1):
            alone.rows.append((sign*idx,))
            visit(idx+1)
            alone.rows.pop()
    visit(1)
    assert len(witnesses)==len({tuple(o) for o,t in witnesses})==4
    baseline = alone.recover(alone.count((0,))[1])
    assert all(t[:-1]==baseline[1][:-1] and t[-1]==1 and baseline[1][-1]==0 for _,t in witnesses)
    print('Single last bit | four distinct active orders, each identical to the reference on all 2,211 earlier responses.')


def scrambles():
    rng = Random(197)
    cnt = 0
    for n in range(1,6):
        formulas = [[],[()],[(1,),(-1,)],[(1,)],[(1,-1)]]
        for _ in range(6):
            formulas.append([tuple(rng.choice((-1,1))*rng.randint(1,n)
                                   for _ in range(rng.randint(1,3))) for _ in range(rng.randint(1,6))])
        for F in formulas:
            sol = solutions(n,F)
            m = History(n,F,(1,))
            for late in [False,True]:
                p = Public(anonymize(m,late,rng.getrandbits(30)))
                for pins in [(),(0,),(1,),(1,0),(1,1),(0,1)]:
                    k = sum(1 for x in product((0,1),repeat=n)
                            if (late or x in sol) and (1,x[0])[:len(pins)]==pins)
                    k += int((0,0)[:len(pins)]==pins)
                    assert k == prove(p,pins)[0]
                    cnt += 1
    print(f'Public decoder | {cnt} count checks on shuffled blocks with randomly renumbered ports.')


def controls():
    n=128
    F=[(i,) for i in range(1,33)]
    for late in [False,True]:
        p = Public(anonymize(History(n,F,(1,2,3,4)),late))
        c,w,_=prove(p,(1,))
        assert c == 2**(128 if late else 96)
        print(f'128 inputs | late = {late}, active orders = 2^{c.bit_length()-1}, peak neighbours = {w}.')
    for n in [4,6,8,10,12]:
        F=[(i,j) for i in range(1,n+1) for j in range(i+1,n+1)]
        m=History(n,F)
        p=Public(anonymize(m))
        c,w,_=prove(p,(1,))
        assert c==n+1 and w>=n-1
        print(f'All positive pairs | n = {n}, active orders = {c}, peak neighbours = {w}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    example()
    scrambles()
    controls()
    print('All public decoding checks passed.')
