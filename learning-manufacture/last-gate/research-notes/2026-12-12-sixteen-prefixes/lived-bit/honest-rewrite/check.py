"""Finite experiments for network.py. Optionally compare to kernel-R closure.step."""
import argparse
import importlib.util
import json
from itertools import product, combinations
from pathlib import Path
from random import Random
from network import step, run, subsets, compile_cnf, build, largest_step

external = None
calls = 0


def read(cells, g, lesson, cap=2):
    global calls
    ours = step(cells,g,lesson,cap)
    if external:
        other = external(cells,g,lesson,cap)
        assert ours == other
    calls += 1
    return ours


def honest(instance):
    c,d,h,k,x,y,b = instance
    assert h[:2] == k[1::-1] and h[2:] == k[2:]
    assert all(0 <= i <= j < 2 for i,j in zip(x,y)) and x!=y
    for order,goal in ((h,x),(k,y)):
        g = (0,)*len(x)
        for L in order:
            g = read(c,g,L)[0]
            assert max(g) < 2
        assert g == goal
    for L in h:
        f,changed,trace = read(c,x,L)
        assert f == x and not changed
        assert read(c,y,L) == (y,False,trace)
    assert largest_step(c,x,y,d) is None


def all_paths(instance,free=True):
    # All finite paths staying below Y. Ignore self-loops and orient by the T read.
    c,d,h,k,x,y,b = instance
    ls = list(subsets(set.union(*map(set,h)) if free else d))
    pending = [x]
    seen = {x}
    edges = {}
    while pending:
        g = pending.pop()
        edges[g] = []
        for L in ls:
            f = read(c,g,L)[0]
            if f == g or any(u>v for u,v in zip(f,y)):
                continue
            assert set(L) <= set(d)
            edges[g].append((L,f))
            if f not in seen:
                pending.append(f)
                seen.add(f)
    stack = [(x,[])]
    wins = []
    while stack:
        state,path = stack.pop()
        if state == y:
            assert len(path)==2
            assert path[0].isdisjoint(path[1]) and path[0]|path[1]==set(d)
            wins.append(int('1' in next(L for L in path if 'T' in L)))
        for L,f in edges[state]:
            stack.append((f,path+[L]))
    return sorted(wins),len(seen),len(ls)


def assignments(n,F):
    return {a for a in product((0,1), repeat=n)
            if all(any(a[abs(x)-1] == (x>0) for x in clause) for clause in F)}


def actual(n,F,universal=False):
    m,E = compile_cnf(n,F)
    instance = build(m,E,universal)
    c,d,h,k,x,y,b = instance
    honest(instance)
    good = set()
    for a in product((0,1),repeat=m):
        first = {'T'} | {str(i if t else -i) for i,t in enumerate(a,1)}
        second = set(d)-first
        mid = read(c,x,first)[0]
        assert mid[b['1']] == a[0]
        finish = read(c,mid,second)[0]
        if finish == y:
            assert run(c,x,[second,first],read) == y
            good.add(a[:n])
    assert good == assignments(n,F)
    return instance


def compare_two_programs():
    rows = []
    for z in [-1,1]:
        C = actual(1,[(z,)],True)
        c,d,h,k,x,y,b = C
        wins,visited,nreads = all_paths(C,False)
        assert wins == [int(z==1)]*2
        first = {'T',str(z)}
        second = set(d)-first
        middle = read(c,x,first)[0]
        rows.append((c,d,h,k,x,y,b,middle,first,second))
        print('Fixed network, unit',z,'states',visited,'possible data reads',nreads,'winning bits',wins)
    lo,hi = rows
    assert lo[:2]==hi[:2] and set(lo[2])==set(hi[2]) and lo[5:7]==hi[5:7]
    changed = [i for i,(l,r) in enumerate(zip(lo[4],hi[4])) if l!=r]
    assert len(changed)==4
    crossed = [i for i,(l,r) in enumerate(zip(lo[2],hi[2])) if l!=r]
    assert len(crossed)==4
    print('Same wiring and target:',len(lo[0]),'cells,',len(lo[4]),'ports,',len(lo[2]),'lessons')
    print('Positions changed by the two adjacent swaps:',crossed,'different start ports:',changed)
    print('Marked port',lo[6]['1'],'before / between / after:',
          [[row[t][row[6]['1']] for t in (4,7,5)] for row in rows])
    out = {'cells':lo[0],'data':lo[1],'marked_port':lo[6]['1'],'Y':lo[5],'runs':[]}
    for _,_,h,k,x,y,b,middle,first,second in rows:
        out['runs'].append(dict(train_X=list(map(sorted,h)),train_Y=list(map(sorted,k)),
                              X=x,first=sorted(first),middle=middle,second=sorted(second)))
    Path(__file__).with_name('example.json').write_text(json.dumps(out,indent=1)+'\n')


def test_pruning():
    rng = Random(737)
    trials = 0
    for _ in range(250):
        u = list(range(4))
        cells = []
        for j in range(6):
            pool = [('x',i) for i in u]+[('c',i) for i in range(j)]
            cells.append((rng.sample(pool,rng.randint(1,3)),rng.randint(1,5)))
        x = tuple(rng.randrange(3) for p,t in cells for _ in p)
        outputs = {}
        for L in subsets(u):
            y = read(cells,x,L,3)[0]
            outputs.setdefault(y,set()).update(L)
        wanted = list(outputs)+[tuple(k+rng.randrange(2) for k in x) for _ in range(5)]
        for y in wanted:
            assert largest_step(cells,x,y,u,3) == outputs.get(y)
            trials += 1
    print('Single-read comparisons with exhaustive inputs:',trials)


def verify():
    compare_two_programs()
    cases = [[],[()],[(1,)],[(-1,)],[(1,),(-1,)],[(1,-1)]]
    for F in cases:
        I = actual(1,F)
        wins,visited,num = all_paths(I)
        assert wins == sorted([a[0] for a in assignments(1,F)]*2)
        print('Five lessons,',F,'states',visited,'possible reads',num,'winning bits',wins)
    n = 2
    pool = [tuple(i*t for i,t in enumerate(signs,1) if t)
            for signs in product([-1,0,1],repeat=n)]
    count = 0
    for k in range(4):
        for F in combinations(pool,k):
            actual(n,F)
            count += 1
    print('Complete two-variable suite (up to three distinct clauses):',count)
    cases = list(product((1,-1),(2,-2),(3,-3)))
    for i,c in enumerate(cases):
        actual(3,[c],True)
        actual(3,[c,(-c[0],),(-c[1],)])
        actual(3,[c,(-c[0],),(-c[1],),(-c[2],)],True)
    actual(2,[(1,-1,2),(-2,-2,-2)],True)
    actual(2,[(1,1,1),(-1,-1,-1)])
    print('Three-literal and repeated-literal cases: 26')
    test_pruning()
    print('Network transitions checked:',calls)
    print('All checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    arg = argparse.ArgumentParser()
    arg.add_argument('--reference',type=Path,help='Path to kernel-R research/order-necessity/closure.py')
    args = arg.parse_args()
    if args.reference:
        spec = importlib.util.spec_from_file_location('reference',args.reference)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        external = module.step
    verify()
