"""Tests for the bit predictor. Point --source to the honest-rewrite directory of PR 63."""
from itertools import product,combinations
from random import Random
from math import comb
from collections import Counter
import sys
import argparse
from pathlib import Path
from read_bit import learn,evaluate,expand,cut,decide,propagate,pin,exact


def network_counter(n,E,universal=False):
    from network import build,run
    from gap import augment
    (cells,d,h,k,x,y,ports),_ = augment(build(n,E,universal))
    assert run(cells,(0,)*len(x),h)==x and run(cells,(0,)*len(x),k)==y
    log = []
    def holes(row):
        start = {'T'} | {str(i if v else -i) for i,v in enumerate(row,1)}
        g = run(cells,x,[start,set(d)-start])
        assert all(u<=v for u,v in zip(g,y))
        r = sum(y)-sum(g)
        log.append(r)
        return r
    return holes,log


def score(E,row):
    first = {'T'} | {str(i if v else -i) for i,v in enumerate(row,1)}
    return sum(len({v in first for v in e})==1 for e in E)


def family(n,s,extra=False):
    # Mark is variable 1, X_n is n+1, the bypass is n+2.
    g = n+2
    f = [(-g,),(g,(n+1)*(2*s-1))]
    for i in range(1,n+1):
        f.extend([(-i,i+1),(i,-i-1)])
    f.extend((i,) for i in range(g+1,g+n+1))
    m = g+n
    if extra:
        for i in range(3):
            a,b,c = m+1,m+2,m+3
            f += [(-g,a)]
            m += 3
    E = {frozenset(['F',*map(str,c)]) for c in f}
    if extra:
        for a in (g+n+1,g+n+4,g+n+7):
            E.add(frozenset(map(str,(a,a+1,a+2))))
    return m,E


def test_family():
    for s in (0,1):
        for extra in (False,True):
            n = 4
            m,E = family(n,s,extra)
            holes,log = network_counter(m,E)
            q = learn(m,holes)
            mins,bit = decide(q)
            print('Chain',n,'bit',s,'attached triples',extra,'reads (pairs)',len(log),
                  'best observed holes',min(log),'bounds',mins,'answer',bit)
            assert bit==s and min(log)>1
            assert len(log) == 1 + m + m*(m-1)//2
            if extra:
                assert mins == ((-3,-3,-1) if s == 0 else (-3,-1,-3))
                assert min(log) == 6+s
            for b in (0,1):
                row = [b]*(n+1)+[1]*(n+1)+([1,0,1]*3 if extra else [])
                assert holes(row)==2
            sol = [s]*(n+1)+[0]+[1]*n+([1,0,1]*3 if extra else [])
            assert holes(sol)==1
    for s in (0,1):
        m,E = family(1,s)
        holes,log = network_counter(m,E,True)
        q = learn(m,holes)
        assert decide(q)[1]==s
        for row in product([0,1],repeat=m):
            assert holes(row)-1==evaluate(q,row)==score(E,row)
    print('Fixed apparatus: both orientations confirmed on all assignments.')


def test_laws():
    for n in range(1,8):
        tables = []
        for s in (0,1):
            m,E = family(n,s)
            freq = Counter()
            for tail in product([0,1],repeat=m-1):
                counts = tuple(1+score(E,(b,)+tail) for b in (0,1))
                freq[counts] += 1
            tables.append(freq)
        num = sum(abs(tables[0][k]-tables[1][k]) for k in set().union(*tables))
        den = 2*sum(tables[0].values())
        assert num*2**(n+1)==den
        for z in range(2*n+1):
            for e in (0,1):
                key = (z+1+e,z+2-e)
                diff = tables[0][key]-tables[1][key]
                assert diff == (0 if z%2 else (-1)**(z//2+e)*comb(n,z//2))
        print('Blind count law n =',n,'TV = 1 /',2**(n+1))


def random_checks():
    rng = Random(231)
    got = missed = pairs = 0
    for n in (3,4,5):
        supports = [('F',)+tuple(map(str,c)) for d in (1,2) for c in combinations(range(1,n+1),d)]
        for trial in range(240):
            E=set()
            for _ in range(rng.randrange(1,2*n+3)):
                r = rng.choice(supports) if trial%2 or rng.randrange(3)==0 else tuple(map(str,rng.sample(range(1,n+1),3)))
                E.add(frozenset(v if v=='F' or rng.randrange(2) else '-'+v for v in r))
            q = learn(n,lambda x:1+score(E,x))
            P = expand(q)
            rows = list(product([0,1],repeat=n))
            for x in rows:
                assert score(E,x)==evaluate(q,x)
                assert evaluate(P,x+tuple(1-i for i in x))==2*score(E,x)
            if trial<10:
                for fix in ({},{0:0,n:1},{0:1,n:0}):
                    assert cut(P,fix)[0]==min(evaluate(P,r) for r in product((0,1),repeat=2*n) if all(r[i]==v for i,v in fix.items()))
            feasible = {x[0] for x in rows if score(E,x)==0}
            answer,stats = exact(q)
            assert bool(feasible)==(answer is not None)
            assert stats['depth']<=max(0,-cut(P,{})[0])
            if len(feasible)==1:
                result2,trace = propagate(q)
                assert result2 in feasible
                result = decide(q)[1]
                if all('F' in e for e in E):
                    assert result is not None
                    pairs += 1
                if result is None:
                    missed+=1
                    print("First pass abstained, propagated:",trace)
                else:
                    assert result in feasible
                    got+=1
    print('720 small tests, forced cases: decided',got,'abstained',missed,'binary only',pairs)



def failures():
    from gap import bypass
    # Fresh counterexample found after the first cut tests.
    F = [(1,3,-2),(-3,-1,2),(3,-1,-2),(-2,-3,-1),(1,-3,2),(3,-1,2)]
    sols = [r for r in product((0,1),repeat=3)
            if all(any((i>0)==r[abs(i)-1] for i in c) for c in F)]
    assert sols==[(0,0,0),(0,1,1)]
    n,E,_ = bypass(3,F)
    holes,log = network_counter(n,E)
    q = learn(n,holes)
    p = pin(q,3,0) # The compiler requires g=0 on any accepted word.
    assert propagate(p)==(None,[])
    assert decide(p)==((-6,-1,-2),None)
    answer,stats = exact(p)
    assert answer[0]==0 and holes(answer[:3]+[0]+answer[3:])==1
    print('Six clauses via gap.bypass:',sols,'minima',decide(p)[0],'exact search',stats)
    for k in (3,4,5,6,7):
        E={frozenset(['F','1'])}
        for j in range(k):
            a=2+j*4
            E.add(frozenset(map(str,(1,a,a+1))))
            E.add(frozenset(map(str,(a,a+2,a+3))))
        q=learn(1+4*k,lambda x:1+score(E,x))
        assert decide(q)[0]==(1-2*k,2-k,-k) and propagate(q)[0] is None
        a,stats=exact(pin(q,0,0))
        assert a is None and stats['nodes']==2**(k-1)-1
        print('Connected family k =',k,'wrong branch nodes',stats['nodes'])


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Run without -O')
    ap = argparse.ArgumentParser()
    ap.add_argument('--source',default=str(Path(__file__).resolve().parents[1]/'honest-rewrite'))
    args = ap.parse_args()
    sys.path.insert(0,args.source)
    test_family()
    random_checks()
    test_laws()
    failures()
    print('All checks passed.')
