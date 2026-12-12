"""Two passive records, one unavoidable zero, and two explicit distance-two paths."""
from network import step, run, subsets, compile_cnf, build
from itertools import product, combinations
from check import assignments, honest


def augment(instance, mark='1', repeat_anchor=True):
    cells,data,h,k,x,y,bit = instance
    ext = cells.copy()
    observed = {}
    for a in ('T','F'):
        ext.append(([('x',a),('x',mark)],1))
        for _ in range(2):
            ext.append(([('c',len(ext)-1),('c',0)],1))
        observed[a] = len(x)+6*len(observed)+4
    x += (1,1,0,1,0,1)*2
    y += (1,1,1,1,1,1)*2
    if repeat_anchor:
        ext.append(([('x','T'),('x','F')],1))
        for _ in range(2):
            ext.append(([('c',len(ext)-1),('c',0)],1))
        x += (1,1,0,1,0,1)
        y += (1,1,1,1,1,1)
    return (ext,data,h,k,x,y,bit),observed


def bypass(n,F):
    # g=true makes the first literal of every guarded clause true.
    g = n+1
    N, G = g, [(-g,)]
    for c in F:
        if len(c)<3:
            G.append((g,)+tuple(c))
        else:
            N += 1
            G.extend([(g,c[0],N),(-N,c[1],c[2])])
    m,E = compile_cnf(N,G)
    # For each original marked orientation, produce an explicit assignment
    # satisfying everything except the unit. Determine each NAE auxiliary locally.
    paths = []
    for mark in (0,1):
        a = {i:False for i in range(1,N+1)}
        a[g] = True
        a[1] = bool(mark)
        def value(t):
            return a[abs(t)] == (t>0)
        k = N
        for c in G:
            if len(c)==3:
                k += 1
                u,v,w = map(value,c)
                a[k] = not u if u == v else False
                assert len({u,v,a[k]})==len({not a[k],w,False})==2
        pos = {'T'} | {str(i if t else -i) for i,t in a.items()}
        paths.append((pos,set(str(t) for i in range(1,m+1) for t in (i,-i)) - pos | {'F'}))
    return m,E,paths


def near(I,read):
    c,d,h,k,x,y,b = I
    allowed = list(subsets(d))
    todo = [x]
    seen = {x}
    holes = set()
    while todo:
        g = todo.pop()
        assert g != y
        miss = [i for i,(l,r) in enumerate(zip(g,y)) if l!=r]
        if len(miss) == 1:
            holes.add(miss[0])
        for L in allowed:
            z = read(c,g,L)[0]
            if z not in seen and all(i<=j for i,j in zip(z,y)):
                seen.add(z)
                todo.append(z)
    return holes,len(seen)


def verify(read=step):
    # Counterexample before adding the second anchor record.
    n,E = compile_cnf(1,[(1,),(-1,)])
    I,R = augment(build(n,E),repeat_anchor=False)
    c,d,h,k,x,y,b = I
    bad = run(c,x,[{'T','F'},{'1'},{'-1'}],read)
    holes = [i for i,(l,r) in enumerate(zip(bad,y)) if l!=r]
    assert len(holes)==1 and holes[0] not in R.values() and all(a<=v for a,v in zip(bad,y))
    print('Uncorrected construction, false one-hole path on contradiction:',holes)
    total = checks = 0
    for u in (False,True):
        for F in [[],[()],[(1,)], [(-1,)], [(1,),(-1,)], [(1,-1)]]:
            n,E = compile_cnf(1,F)
            I,R = augment(build(n,E,u))
            honest(I)
            holes,states = near(I,read)
            assert holes == {R['T' if a[0] else 'F'] for a in assignments(1,F)}
            total += states
            checks += 1
    print('Exhaustive searches below the honest target:',checks,'states:',total)
    paths_checked = canonical = 0
    cases = [[],[()],[(1,)], [(-1,)], [(1,),(-1,)], [(1,-1)],[(1,2)],[(1,-2,1),(-1,)],[(1,1,1),(-1,-1,-1)]]
    for F in cases:
        m,E,paths = bypass(2,F)
        for u in (False,True):
            I,R = augment(build(m,E,u))
            honest(I)
            c,d,h,k,x,y,b = I
            common = []
            for t,path in enumerate(paths):
                for seq in (path,path[::-1]):
                    end = run(c,x,seq,read)
                    assert all(i<=j for i,j in zip(end,y))
                    miss = {i for i,(a,z) in enumerate(zip(end,y)) if a!=z}
                    assert len(miss)==2 and R['T' if t else 'F'] in miss
                    common.append(miss-set(R.values()))
                    paths_checked += 1
            assert len(common[0])==1 and all(s==common[0] for s in common)
            if u and F == [(1,)]:
                print('Fixed example with bypass, holes T / F:',R,'shared missing port:',min(common[0]))
            possible = set()
            for a in product((False,True),repeat=m):
                pos = {'T'} | {str(i if t else -i) for i,t in enumerate(a,1)}
                z = run(c,x,[pos,set(d)-pos],read)
                assert all(i<=j for i,j in zip(z,y))
                diff = {i for i,(v,w) in enumerate(zip(z,y)) if v!=w}
                assert R['T' if a[0] else 'F'] in diff
                if len(diff)==1:
                    possible.add(int(a[0]))
                canonical += 1
            assert possible == {a[0] for a in assignments(2,F)}
    print('Explicit two-hole paths in both orders:',paths_checked)
    print('Complete assignment paths on the guarded examples:',canonical)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()
