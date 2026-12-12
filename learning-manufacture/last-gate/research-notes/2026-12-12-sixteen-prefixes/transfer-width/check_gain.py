"""Finite tests. Run with Python 3.10+ and assertions enabled."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import json
import simultaneous as sg
import anchored as tw
import parity_repair as pr
import stress


rng=Random(27539)


def test_weighted():
    C=list(product((1,-1),(2,-2),(3,-3)))
    checked=0
    for flags in range(1,255): # all nonempty proper subsets
        f=[c for j,c in enumerate(C) if (flags>>j)&1]
        vs,enc=sg.masks(f)
        for scheme in range(3):
            weights=[[1]*len(f),[1<<i for i in range(len(f))],
                     [rng.randrange(1,100) for c in f]][scheme]
            poly=sg.objective(enc,weights)
            values=[]
            for x in range(8):
                word={v:(x>>j)&1 for j,v in enumerate(vs)}
                value=sum(w*(1 if tw.true(c,word) else -7) for c,w in zip(f,weights))
                assert value==sg.evaluate(poly,x)
                values.append(value)
            assert max(values)==sum(weights)
            var=sum(t*t for t in poly.values())
            assert sum(v*v for v in values)==8*var
            assert sum(v**3 for v in values)**2 <= 64*64*var**3
            beta=sg.ceiling_root(64*var)
            a,b=sg.score(poly,beta)
            assert 8*a==sum(v*(v+beta)**2 for v in values)
            assert 8*b==sum((v+beta)**2 for v in values)
            ans=sg.response(enc,weights,len(vs))
            assert values[ans]>0 and 81*values[ans]**2>=var
            checked+=1
    print(f'Weighted Fourier, moment and response checks: {checked} on all 254 nonempty satisfiable clause sets on one triple.')


def test_stochastic():
    for _ in range(150):
        n=rng.randrange(4,11)
        hidden={i:rng.randrange(2) for i in range(1,n+1)}
        M=rng.randrange(2,32)
        f=[]
        while len(f)<M:
            c=tuple(i*rng.choice((-1,1)) for i in rng.sample(list(hidden),3))
            if tw.true(c,hidden):
                f.append(c)
        vs,enc=sg.masks(f)
        weights=[rng.randrange(1,25) for c in f]
        p=sg.objective(enc,weights)
        total=sum(weights)
        degree=max(Counter(abs(l) for c in f for l in c).values())
        answer=sg.response(enc,weights,len(vs))
        achieved=sg.evaluate(p,answer)
        variance=sum(v*v for v in p.values())
        assert 81*achieved**2>=variance and achieved>0
        assert achieved*max(64,18*degree)>=total
        assert 7*M*variance>=total**2
        candidate=pr.recover(f)
        assert candidate is None or all(tw.true(c,candidate) for c in f)
    print('Seeded planted formulas with nonuniform weights: 150 responses met both lower bounds.')


def test_stress():
    for n in (16,64):
        scores=stress.compare(n,do_tilt=n==16)
        F,_=stress.instance(n)
        obs=pr.observed(F)
        assert pr.affine(obs,list(range(1,3*n+1))) is None
        corrected,votes=pr.majority(obs)
        assert all(t==n-1 for t,bad in votes.values())
        assert sum(obs[e]!=corrected[e] for e in obs)==2
        base,directions=pr.affine(corrected,list(range(1,3*n+1)))
        assert (1<<len(directions))==4*n
        perm=list(range(1,3*n+1))
        rng.shuffle(perm)
        perm=[i*rng.choice((1,-1)) for i in perm]
        scrambled=[tuple(perm[abs(t)-1]*(1 if t>0 else -1) for t in rng.sample(c,3)) for c in F]
        rng.shuffle(scrambled)
        word=pr.recover(scrambled)
        assert word and all(tw.true(c,word) for c in scrambled)
        print(f'n={n}, clauses={len(F)}, linear/parallel'+('/tilt' if n==16 else '')+
              f' scores {scores} of {len(F)}. Inconsistent raw signs. Two repaired. Scrambled witness verified.')
    # An additional error test with linear local corruption and no variable ordering.
    n=64
    F,_=stress.instance(n)
    truth=pr.majority(pr.observed(F))[0]
    noisy=dict(truth)
    counts=Counter()
    for S in rng.sample(list(noisy),len(noisy)):
        if all(counts[i]<10 for i in S):
            noisy[S]^=1
            counts.update(S)
    fixed,votes=pr.majority(noisy)
    assert fixed==truth and 6*max(counts.values())<n-1
    print(f'Additional sign-level test: corrected {sum(counts.values())//3} corruptions, at most 10 per variable.')


def test_tables():
    data=json.loads(Path(__file__).with_name('fixture.json').read_text())
    F=data['clauses']
    assert all(tw.true(c,dict(enumerate(data['witness'],1))) for c in F)
    assert pr.recover(F) is None
    short=sg.construct(F,7)
    assert len({tuple(z.values()) for z in short})==7
    inst=tw.compile_formula(F)
    table,A=sg.improved_table(inst)
    w=max(map(len,A))
    assert w==0
    assert all(not tw.bad(inst['rows'],y) for y in table[:2])
    print(f'Planted 60-clause fixture: 7 distinct initial words at horizon 7, verified width {w} at K={inst["k"]}.')
    F8=list(product((1,-1),(2,-2),(3,-3)))
    for F0 in (F8,F8[:-1]+[F8[0]]):
        inst=tw.compile_formula(F0)
        base=tw.at_threshold(inst)
        table,A=sg.improved_table(inst)
        for i in range(inst['k']):
            x=tw.probe(inst,i)
            assert all(inst['s']+i in A[j] for j in tw.bad(inst['rows'],tw.evaluate(inst,table,x)))
        for _ in range(100):
            x={j:rng.randrange(2) for j in range(1,max(inst['cycle'])+1)}
            x[inst['m']]=0
            y=tw.evaluate(inst,table,x)
            bad=tw.bad(inst['rows'],x)
            assert y[inst['m']]==1 and all(bad&A[j] for j in tw.bad(inst['rows'],y))
        print(f'K=201, s={inst["s"]}, affine sample width {max(map(len,base[1]))}, achieved {max(map(len,A))}.')
    print('Checked supports on 402 isolated probes and 200 other source words.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    test_weighted()
    test_stochastic()
    test_stress()
    test_tables()
    print('All checks passed. The asymptotic claims require the proofs.')
