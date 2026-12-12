"""Exact-cover search on bipartite zero/three instances. Python 3.10+.

Input rows list the left neighbors of each right vertex. Each right row sums
to one, every left variable gives its value to all three incident edges.
Rational arithmetic, no external dependencies. See the accompanying note
for the distinction between the search tree and the LP routine.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import random
import sys
import json


def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length()-1
        mask ^= lsb


def mask_of(vs):
    return sum(1 << v for v in vs)


def columns(rows, active):
    data = {v:0 for v in bits(active)}
    for i, row in enumerate(rows):
        for v in row:
            if active >> v & 1:
                data[v] |= (1<<i)
    return data


def binary_scan(cols, order):
    """Incremental column basis. Every dependency is a fundamental circuit."""
    seen, basis, circuits = {}, [], []
    for v in order:
        column, comb = cols[v], 1<<v
        while column:
            t = column.bit_length()-1
            if t not in seen:
                seen[t]=(column,comb)
                basis.append(v)
                break
            c,h=seen[t]
            column ^= c
            comb ^= h
        if not column:
            circuits.append(comb)
    return basis,circuits


def color(rows,mask):
    """Sign a binary mask or return a closed odd cycle in its paired graph."""
    adj = {v:[] for v in bits(mask)}
    for row in rows:
        inside = [v for v in row if mask>>v&1]
        if not inside:
            continue
        if len(inside)!=2:
            raise ValueError('Not a binary kernel vector')
        u,v=inside
        adj[u].append(v)
        adj[v].append(u)
    signs,parent={},{}
    for a in adj:
        if a in signs:
            continue
        parent[a]=None
        signs[a]=1
        q=[a]
        for u in q:
            for v in adj[u]:
                if v not in signs:
                    signs[v]=-signs[u]
                    parent[v]=u
                    q.append(v)
                elif signs[v]==signs[u]:
                    path1=[u]
                    while parent[path1[-1]] is not None:
                        path1.append(parent[path1[-1]])
                    path2=[v]
                    while path2[-1] not in path1:
                        path2.append(parent[path2[-1]])
                    cycle=path1[:path1.index(path2[-1])+1] + path2[-2::-1]+[u]
                    assert len(cycle)%2==0 and len(cycle)>=4
                    return None,cycle
    return signs,[]


def obstruction_analysis(rows,n,limit=16):
    """For small examples only, enumerate *minimal* binary dependences."""
    cols=columns(rows,(1<<n)-1)
    basis,fund=binary_scan(cols,range(n))
    if len(fund)>limit:
        raise ValueError('Nullity too large for diagnostic enumeration')
    masks=[0]
    for h in fund:
        masks += [g^h for g in masks]
    minimal, bad=[],[]
    for h in sorted(masks[1:],key=int.bit_count):
        if any((c&h)==c for c in minimal):
            continue
        minimal.append(h)
        if color(rows,h)[1]:
            bad.append(h)
    beta = len(binary_scan(dict(enumerate(bad)),range(len(bad)))[0])
    return {'beta':beta,'nullity':len(fund),'basis':basis,'fund':fund,
            'circuits':minimal,'bad':bad}


def valid(rows,mask,pins=None):
    return all(sum((mask>>v)&1 for v in row)==1 for row in rows) and all(
        ((mask>>v)&1)==b for v,b in (pins or {}).items())


def generate(n,rng):
    for _ in range(600):
        a=list(range(n))*3
        rng.shuffle(a)
        rows=[tuple(sorted(a[i:i+3])) for i in range(0,len(a),3)]
        if all(len(set(row))==3 for row in rows):
            return sorted(rows)
    raise RuntimeError('Sampling a graph failed')


def simplex(rows, real):
    """Phase I with Bland's rule. Exact; polynomial bound on *pivots* not assumed.

    All right sides are one. Use private artificial columns t_i, initially
    basic. Dictionary x_B = rhs - M x_N. At optimality, if the sum of
    artificials is positive, -1 times the reduced costs of their columns
    with the objective coefficients restored gives a Farkas multiplier.
    """
    base=max(real,default=-1)+1
    m=len(rows)
    artificial=list(range(base,base+m))
    piv=artificial[:]
    mat=[{v:Q(1) for v in row} for row in rows]
    rhs=[Q(1)]*m
    cost=Q(m)
    rc=Counter()
    for r in mat:
        rc.subtract(r)
    rc=dict(rc)
    count=0

    def subtract(row, value, pivot_row):
        for v,c in pivot_row.items():
            z=row.get(v,0)-value*c
            if z:
                row[v]=z
            else:
                row.pop(v,None)
    while cost:
        enter=min((v for v,k in rc.items() if k<0),default=None)
        if enter is None:
            # dual pi = c_B B^-1, with pi*A<=0 and sum(pi)>0
            pi=[Q(1)-rc.get(v,0) for v in artificial]
            assert sum(pi)==cost>0
            check=Counter()
            for row,a in zip(rows,pi):
                for v in row:
                    check[v]+=a
            assert all(x<=0 for x in check.values())
            return None,pi,count
        _,leave,i=min((rhs[i]/row[enter],piv[i],i)
                      for i,row in enumerate(mat) if row.get(enter,0)>0)
        factor=mat[i].pop(enter)
        pivot_row={v:x/factor for v,x in mat[i].items()}
        pivot_row[leave]=Q(1)/factor
        piv[i]=enter
        mat[i]=pivot_row
        rhs[i]/=factor
        for j,r in enumerate(mat):
            if i==j:
                continue
            z=r.pop(enter,0)
            if z:
                rhs[j]-=z*rhs[i]
                subtract(r,z,pivot_row)
        z=rc.pop(enter)
        cost+=z*rhs[i]
        subtract(rc,z,pivot_row)
        count+=1
    x={v:t for v,t in zip(piv,rhs) if t}
    assert all(v in real and 0<t<=1 for v,t in x.items())
    assert all(sum(x.get(v,0) for v in r)==1 for r in rows)
    return x,None,count


def reduce_pins(rows,pins):
    a=dict(pins)
    while True:
        before=len(a)
        new=[]
        for row in rows:
            ones=sum(a.get(v,0) for v in row)
            live=tuple(v for v in row if v not in a)
            if ones>1 or not (ones or live):
                return None,None
            if ones:
                for v in live:
                    a[v]=0
            elif len(live)==1:
                a[live[0]]=1
            else:
                new.append(live)
        if len(a)==before:
            return tuple(new),a
        rows=new


def pieces(rows):
    by=defaultdict(list)
    for i,r in enumerate(rows):
        for v in r:
            by[v].append(i)
    seen=set()
    out=[]
    for i in range(len(rows)):
        if i not in seen:
            seen.add(i)
            q=[i]
            for j in q:
                for v in rows[j]:
                    for k in by[v]:
                        if k not in seen:
                            q.append(k)
                            seen.add(k)
            out.append(tuple(rows[u] for u in q))
    return out


def rational_column_dependence(rows,support):
    """True if columns on support are rationally dependent."""
    basis={}
    for v in support:
        vector={j:Q(1) for j,r in enumerate(rows) if v in r}
        while vector:
            pivot=min(vector)
            f=vector[pivot]
            if pivot not in basis:
                basis[pivot]={k:l/f for k,l in vector.items()}
                break
            for j,c in basis[pivot].items():
                t=vector.get(j,0)-f*c
                if t:
                    vector[j]=t
                else:
                    vector.pop(j,None)
        if not vector:
            return True
    return False


def inspect_vertex(rows,x):
    """Either return a split circuit or an integral-lattice obstruction."""
    live=sorted({v for r in rows for v in r})
    cols=columns(rows,mask_of(live))
    order=sorted(x)+[v for v in live if v not in x]
    basis,circuits=binary_scan(cols,order)
    for h in circuits:
        signs,cycle=color(rows,h)
        if cycle:
            return {'kind':'split','mask':h,'cycle':cycle,
                    'inside_support':all(v in x for v in bits(h))}
    # If all fundamental circuits sign, every column has integral coordinates
    # in the scanned basis. Its rational independence follows from mod 2.
    assert set(x)<=set(basis) and any(t.denominator>1 for t in x.values())
    return {'kind':'lattice','basis':basis,'fractional_vertex':x}


def project_pair_component(rows,mask,outer):
    """Exact extension through a connected binary circuit. Values on every
    variable outside the circuit are specified by outer. Returns all extensions.
    """
    inside=set(bits(mask))
    adj=defaultdict(list)
    anchors=[]
    for r in rows:
        hit=[v for v in r if v in inside]
        load=sum(outer[v] for v in r if v not in inside)
        if not hit:
            if load!=1:
                return []
            continue
        if len(hit)!=2:
            raise ValueError('not an even mask')
        u,v=hit
        adj[u].append((v,load))
        adj[v].append((u,load))
        if load:
            anchors.append(u)
    root=anchors[0] if anchors else min(inside)
    out=[]
    for start in ([0] if anchors else [0,1]):
        assigned={root:start}
        q=[root]
        failed=False
        for u in q:
            for v,z in adj[u]:
                target=1-z-assigned[u]
                if target not in (0,1) or assigned.get(v,target)!=target:
                    failed=True
                    break
                if v not in assigned:
                    assigned[v]=target
                    q.append(v)
            if failed:
                break
        if not failed:
            assert assigned.keys()==inside
            out.append({**outer,**assigned})
    return out


def solve(rows,pins=None,stats=None,trace=None,priority=()):
    """Exact solver. Rows of size <=3. Deliberately never enumerates K."""
    rows=tuple(tuple(r) for r in rows)
    if not all(1<=len(r)<=3 and len(set(r))==len(r) and min(r)>=0 for r in rows):
        raise ValueError('one to three distinct nonnegative IDs per row')
    pins={} if pins is None else dict(pins)
    if not all(b in (0,1) for b in pins.values()):
        raise ValueError('bad pin')
    if stats is None:
        stats=Counter()
    priority=set(priority)
    def visit(rr,pp,depth):
        stats['nodes']+=1
        stats['depth']=max(stats['depth'],depth)
        reduced,fixed=reduce_pins(rr,pp)
        if reduced is None:
            stats['pinned_no']+=1
            return None
        if not reduced:
            return fixed
        blocks=pieces(reduced)
        if len(blocks)>1:
            for block in blocks:
                part=visit(block,{},depth)
                if part is None:
                    return None
                fixed.update(part)
            return fixed
        vs={v for r in reduced for v in r}
        x,pi,count=simplex(reduced,vs)
        stats['lp']+=1
        stats['pivots']+=count
        if x is None:
            stats['lp_no']+=1
            return None
        if all(t==1 for t in x.values()):
            stats['lp_yes']+=1
            return {**fixed,**{v:int(v in x) for v in vs}}
        cert=inspect_vertex(reduced,x)
        if trace is not None:
            trace.append((depth,cert))
        if cert['kind']=='lattice':
            stats['lattice_no']+=1
            return None
        stats['branches']+=1
        stats['inside' if cert['inside_support'] else 'outside']+=1
        # Use a priority coordinate or a cycle vertex. Use the LP preference only
        # for branch order. Both choices are retained until certified.
        candidates=priority.intersection(bits(cert['mask'])) or cert['cycle'][:-1]
        v=max(candidates,key=lambda v:(x.get(v,0),-v))
        first=int(x.get(v,0)>=Q(1,2))
        for value in (first,1-first):
            part=visit(reduced,{v:value},depth+1)
            if part is not None:
                return {**fixed,**part}
        return None
    point=visit(rows,pins,0)
    if point is None:
        return None
    assert all(sum(point[v] for v in r)==1 for r in rows)
    assert all(point[v]==b for v,b in pins.items())
    return point


def row_regions(rows,marks):
    """Enumerate marked row components exposed by removing <=2 column nodes.
    The internal rows and true boundary are recovered in original coordinates.
    """
    occ=defaultdict(list)
    for i,r in enumerate(rows):
        for v in r:
            occ[v].append(i)
    assert all(len(s)==3 for s in occ.values())
    found={}
    for size in range(3):
        for cut in combinations(sorted(occ),size):
            seen=set()
            for mark in marks:
                if mark in cut or occ[mark][0] in seen:
                    continue
                q=[occ[mark][0]]
                seen.add(q[0])
                for i in q:
                    for v in rows[i]:
                        if v not in cut:
                            for j in occ[v]:
                                if j not in seen:
                                    seen.add(j)
                                    q.append(j)
                if size and len(q)==len(rows):
                    continue
                key=tuple(sorted(q))
                if key not in found:
                    counts=Counter(v for i in key for v in rows[i])
                    boundary=tuple(sorted(v for v,c in counts.items() if c<3))
                    assert set(boundary)<=set(cut)
                    internal=tuple(j for j,m in enumerate(marks) if counts[m]==3)
                    found[key]=(internal,boundary)
    return sorted(((key,js,b) for key,(js,b) in found.items()),
                  key=lambda item:(len(item[0]),item[1],item[0]))


def marked_bit(rows,marks,row_cap=None):
    """One safe coordinate. Local certificates are valid even without a promise.
    The fallback outside the cap needs the single-live-index promise.
    """
    rows=tuple(tuple(r) for r in rows)
    marks=tuple(marks)
    occ=Counter(v for row in rows for v in row)
    if len(marks)!=4 or not all(v in occ for v in marks):
        raise ValueError('supply the four marked column IDs in low-bit-first order')
    if not all(c==3 for c in occ.values()):
        raise ValueError('every column must occur three times')
    if not all(1<=len(r)<=3 and len(set(r))==len(r) and min(r)>=0 for r in rows):
        raise ValueError('invalid rows')
    components=pieces(rows)
    options=[(len(C),j,C) for C in components for j,v in enumerate(marks)
             if any(v in r for r in C)]
    size,j,component=min(options,key=lambda item:item[:2])
    if row_cap is None:
        row_cap=min(24,size-1)
    stats=Counter()
    for where,js,boundary in row_regions(rows,marks):
        if len(where)>row_cap:
            break
        local=[rows[i] for i in where]
        oc=Counter(v for r in local for v in r)
        patterns=[dict(zip(boundary,word)) for word in product((0,1),repeat=len(boundary))
                  if (sum(oc[v]*b for v,b in zip(boundary,word))-len(local))%3==0]
        assert len(patterns)<=2
        for bitpos in js:
            v=marks[bitpos]
            possible=[t for t in (0,1)
                      if any(solve(local,{**pin,v:t},stats) is not None
                             for pin in patterns)]
            if len(possible)<2:
                return dict(position=bitpos,value=possible[0] if possible else 0,
                            source='local' if possible else 'empty',
                            rows=len(local),row_indices=where,boundary=boundary,
                            patterns=len(patterns),stats=dict(stats))
    # If there is a global solution, every local witness in an entire
    # connected component can be combined with the rest of that solution.
    ans=solve(component,stats=stats)
    return dict(position=j,value=ans[marks[j]] if ans else 0,
                source='component' if ans else 'empty',rows=size,stats=dict(stats))


TRAP=[(0,5,6),(0,5,7),(0,7,8),(1,2,5),(1,2,8),(1,3,6),(2,4,8),(3,4,6),(3,4,7)]
PREFERENCE=[(0,1,4),(0,1,7),(0,2,5),(1,6,7),(2,3,6),(2,7,8),
            (3,4,8),(3,5,6),(4,5,8)]
BLOCK=[(0,4,6),(0,7,12),(0,12,14),(1,2,11),(1,5,12),(1,5,16),
       (2,5,17),(2,7,11),(3,6,15),(3,8,17),(3,10,13),(4,7,11),
       (4,8,10),(6,8,14),(9,10,15),(9,13,17),(9,15,16),(13,14,16)]


def ring(t):
    """The first four copies export 6, any further copies export 4."""
    if t<4:
        raise ValueError('at least four copies')
    link=[6]*4+[4]*(t-4)
    return [tuple(18*((i+1)%t)+link[(i+1)%t] if k==0 and v==link[i]
                  else 18*i+v for v in r)
            for i in range(t) for k,r in enumerate(BLOCK)]


def prism(k):
    """C_(2k) x K_2. Duplicate the incident list at each black vertex."""
    assert k>=2
    m=2*k
    out=[]
    for j in range(2):
        for i in range(m):
            r=(j*m+(i-1)%m,j*m+i,2*m+i)
            out.append(r)
            if (i+j)%2==0:
                out.append(r)
    return out


def parity_solutions(rows,n):
    """Checks only. All-ones is a particular solution for triples."""
    assert all(len(row)==3 for row in rows)
    B,H=binary_scan(columns(rows,(1<<n)-1),range(n))
    if len(H)>16:
        raise ValueError('Too many binary solutions for the diagnostic')
    candidates=[(1<<n)-1]
    for h in H:
        candidates += [s^h for s in candidates]
    return candidates


def support_of(x):
    return mask_of(v for v,b in x.items() if b)


def test_examples():
    d=obstruction_analysis(TRAP,9)
    assert d['fund']==[30,201,293] and d['bad']==[498] and d['beta']==1
    assert (30^201^293)==498
    assert all(color(TRAP,h)[0] for h in d['fund'])
    point={v:Q(1,2) for v in bits(498)}
    assert all(sum(point.get(v,0) for v in r)==1 for r in TRAP)
    assert not rational_column_dependence(TRAP,point)
    assert inspect_vertex(TRAP,point)['mask']==498
    assert sum(valid(TRAP,s) for s in range(512))==4
    tested=0
    for h in d['circuits']:
        outside=[v for v in range(9) if not (h>>v&1)]
        for word in product([0,1],repeat=len(outside)):
            pin=dict(zip(outside,word))
            ref={s for s in range(512) if valid(TRAP,s,pin)}
            got={support_of(z) for z in project_pair_component(TRAP,h,pin)}
            assert got==ref
            tested+=1
    print('Basis trap: 3 signed fundamental circuits, XOR 498 obstructed.')
    print('Boundary projections checked against all 512 words:',tested)
    x=simplex(PREFERENCE,range(9))[0]
    c=inspect_vertex(PREFERENCE,x)
    v=max(c['cycle'][:-1],key=lambda v:(x.get(v,0),-v))
    assert v==1 and x[v]==Q(1,2)
    assert [s for s in range(512) if valid(PREFERENCE,s)]==[mask_of([0,6,8])]
    for b in (0,1):
        rr,_=reduce_pins(PREFERENCE,{1:b})
        assert simplex(rr,range(9))[0] is not None
    assert solve(PREFERENCE)[1]==0
    print('The first LP preference loses the unique cover on 9 columns.')
    for k in range(2,7):
        rr=prism(k)
        assert set(Counter(v for r in rr for v in r).values())=={3}
        assert len(pieces(rr))==1
        # The proof covers all k. The enumeration is only a small check.
        if k<=4:
            d=obstruction_analysis(rr,6*k)
            assert d['beta']==0 and d['nullity']==2*k+1
        stats=Counter()
        assert solve(rr,stats=stats) and not stats['branches']
    # K4 triples give an invertible binary matrix, but no integral cover.
    k4=[tuple(j for j in range(4) if j!=i) for i in range(4)]
    stats=Counter()
    assert solve(k4,stats=stats) is None and stats['lattice_no']==1
    print('Prisms solved without branching. K4 triple system rejected by lattice.')


def test_ring():
    b=obstruction_analysis(BLOCK,18)
    assert b['nullity']==3 and b['beta']==3
    assert b['fund']==[58303,81461,157931]
    assert set(b['bad'])=={166740,81461,122250,157931,58303,218846}
    relation=0
    for i in (0,2,4,5,12,13,14,16):
        relation ^= mask_of(BLOCK[i])
    assert not relation
    covers=[s for s in parity_solutions(BLOCK,18) if valid(BLOCK,s)]
    assert set(covers)=={203840,43297}
    for h in (81461,122250,157931,166740):
        edges=[tuple(v for v in r if (h>>v)&1) for r in BLOCK[1 if h==166740 else 0:]]
        assert len(pieces([r for r in edges if r]))==1 and h in b['bad']
    a=obstruction_analysis(ring(4),72)
    assert a['beta']==a['nullity']==9
    assert len(a['bad'])==267 and len(a['circuits'])==268
    yes=43297
    wrongparity=104212
    half=58303
    assert all(6 not in set(bits(s)) for s in (yes,wrongparity,half))
    assert 11 not in set(bits(wrongparity|half))
    assert all(sum((wrongparity>>v)&1 for v in r)%2==1 for r in BLOCK)
    assert all(sum((half>>v)&1 for v in r)==2 for r in BLOCK)
    marks=[11,29,47,65]
    rng=random.Random(144)
    checks=0
    for t in (4,5,6,7):
        rr=ring(t)
        n=t*18
        assert len(pieces(rr))==1 and len(set(rr))==n
        assert set(Counter(v for r in rr for v in r).values())=={3}
        sols=parity_solutions(rr,n)
        assert len(sols)==(1<<(2*t+1))
        # A basis of obstructed circuits, checked without listing all circuits.
        ob=[h<<(18*i) for i in range(t)
            for h in ((81461,122250) if i<4 else (122250,157931))]
        ob.append(sum(166740<<(18*i) for i in range(t)))
        assert len(binary_scan(dict(enumerate(ob)),range(len(ob)))[0])==2*t+1
        for h in ob:
            edges=[tuple(v for v in r if (h>>v)&1) for r in rr]
            assert len(pieces([r for r in edges if r]))==1 and color(rr,h)[1]
        covers=[s for s in sols if valid(rr,s)]
        assert len(covers)==(2 if t==4 else 1<<(t-4))
        assert all(all(s>>v&1 for v in marks) for s in covers)
        for word in product((0,1),repeat=4):
            par=sum((yes if bit else wrongparity)<<(18*i)
                    for i,bit in enumerate(word+(1,)*(t-4)))
            dbl=[(2*((yes>>v)&1) if bit else (half>>v)&1)
                 for bit in word+(1,)*(t-4) for v in range(18)]
            assert all(sum((par>>v)&1 for v in r)%2==1 for r in rr)
            assert all(sum(dbl[v] for v in r)==2 for r in rr)
            assert all((par>>v)&1==bit and dbl[v]==2*bit for v,bit in zip(marks,word))
            checks+=1
        print(f'{t} blocks: {n} rows, {len(sols)} parity points, {len(covers)} covers, index 15.')
    for trial in range(12):
        t=4 if trial<10 else 6
        rr=ring(t)
        perm=list(range(18*t))
        rng.shuffle(perm)
        shuffled=[tuple(perm[v] for v in rng.sample(r,3)) for r in rr]
        rng.shuffle(shuffled)
        res=marked_bit(shuffled,[perm[v] for v in marks])
        assert res['source']=='local' and res['value']==1 and res['rows']==18
        assert res['patterns']==2 and res['stats']['depth']<=2
        assert len(res['boundary'])==2
        assert {k//18 for i in res['row_indices'] for k in [
            next(perm.index(v) for v in shuffled[i] if v not in res['boundary'])
        ]}=={res['position']}
    print('Independent real and parity lifts:',checks,'patterns. Recovered 18 rows on 12 scrambles.')
    base=prism(2)
    extra=[tuple(v+12 for v in r) for r in ring(6)]
    res=marked_bit(base+extra,[0,23,41,59])
    assert res['source']=='component' and res['position']==0 and res['rows']==12
    assert not res['stats'].get('branches',0)
    print('Disconnected control: one 12-row marked component sufficed.')


def test_random():
    rng=random.Random(5041)
    totals=Counter()
    ncases=0
    yes=0
    for n in (6,9,12,15):
        for trial in range(65):
            rr=generate(n,rng)
            pin={v:rng.randrange(2) for v in rng.sample(range(n),trial%4)}
            d=obstruction_analysis(rr,n)
            solutions=[mask_of(c) for c in combinations(range(n),n//3)
                       if valid(rr,mask_of(c),pin)]
            # Each selected column contributes 3 to the sum of all n rows.
            trace=[]
            stats=Counter()
            point=solve(rr,pin,stats,trace)
            assert (point is not None)==bool(solutions)
            if point is not None:
                assert support_of(point) in solutions
                yes+=1
            assert stats['depth']<=d['beta']
            for depth,cert in trace:
                if cert['kind']=='split':
                    assert cert['mask'] in d['bad']
                    path=cert['cycle']
                    assert path[0]==path[-1] and (len(path)-1)%2
                    assert len(set(path[:-1]))==len(path)-1
                    assert all(any(u in r and v in r for r in rr)
                               for u,v in zip(path,path[1:]))
            if d['bad']:
                hitting=set()
                for h in d['bad']:
                    if not any((h>>v)&1 for v in hitting):
                        hitting.add(min(bits(h)))
                other=Counter()
                assert (solve(rr,pin,other,priority=hitting) is not None)==bool(solutions)
                assert other['depth']<=min(len(hitting),d['beta'])
            totals.update(stats)
            ncases+=1
    print(f'{ncases} regular systems checked by exhaustive cover search, {yes} feasible.')
    print('Splits:',totals['branches'],'inside support:',totals['inside'],
          'outside:',totals['outside'],'lattice rejections:',totals['lattice_no'],
          'LP rejections:',totals['lp_no'])
    # General residual rows, including pairs, triples, and units.
    small=0
    for n in range(3,10):
        for trial in range(45):
            rr=[tuple(rng.sample(range(n),rng.choice((1,2,2,3,3,3))))
                for _ in range(rng.randrange(2,n+5))]
            pin={v:rng.randrange(2) for v in rng.sample(range(n),trial%3)}
            matches=[w for w in range(1<<n) if valid(rr,w,pin)]
            ref=bool(matches)
            forced=ternary_pins(rr)
            assert not ref or (forced is not None and
                               all(valid(rr,w,forced) for w in matches))
            stats=Counter()
            a=solve(rr,pin,stats)
            assert (a is not None)==ref
            assert stats['depth']<=obstruction_analysis(rr,n)['beta']
            small+=1
    print(f'{small} additional mixed-arity tests agree with all-word enumeration.')


def pair_certificate(rows,marks):
    """Find a ternary row combination forcing a marked Boolean bit.
    Returns a verifiable linear witness modulo 3, or None on abstention.
    """
    basis={}
    def add(a,b,f):
        for v,c in b.items():
            w=(a.get(v,0)+f*c)%3
            if w:
                a[v]=w
            else:
                a.pop(v,None)
    def reduce_row(vec,word,rhs):
        for u in sorted(basis):
            if u in vec:
                a,b,c=basis[u]
                k=-vec[u]
                add(vec,a,k)
                add(word,b,k)
                rhs=(rhs+k*c)%3
        return vec,word,rhs
    for i,r in enumerate(rows):
        a,b,c=reduce_row(dict.fromkeys(r,1),{i:1},1)
        if not a:
            if c:
                return dict(source='empty-mod3',position=0,value=0,coeff=b,residue=c)
            continue
        lead=min(a)
        if a[lead]==2:
            a={k:(2*v)%3 for k,v in a.items()}
            b={k:(2*v)%3 for k,v in b.items()}
            c=(2*c)%3
        basis[lead]=(a,b,c)
    live=sorted({v for r in rows for v in r})
    for j,m in enumerate(marks):
        targets=[(None,0)]+[(u,s) for u in live if u!=m for s in (1,2)]
        for v,s in targets:
            vec={m:1}
            if v is not None:
                vec[v]=s
            a,b,c=reduce_row(vec,{},0)
            if a:
                continue
            residue=(-c)%3
            values={x for x in (0,1) for y in (0,1) if (x+s*y)%3==residue}
            if len(values)<2:
                return dict(source='pair-mod3' if values else 'empty-mod3',position=j,
                            value=min(values,default=0),other=v,sign=s,residue=residue,
                            coeff={i:(-t)%3 for i,t in b.items()})
    return None


def verify_pair(rows,marks,cert):
    """Rebuild the claimed row combination independently."""
    left=Counter()
    for i,w in cert['coeff'].items():
        for v in rows[i]:
            left[v]+=w
    lhs={k:v%3 for k,v in left.items() if v%3}
    residue=sum(cert['coeff'].values())%3
    assert residue==cert['residue']
    if not lhs:
        assert residue and cert['source']=='empty-mod3'
        return
    m=marks[cert['position']]
    rhs={m:1}
    if cert['other'] is not None:
        rhs[cert['other']]=cert['sign']
    assert lhs==rhs
    possible={x for x in (0,1) for y in (0,1) if (x+cert['sign']*y)%3==residue}
    assert possible==({cert['value']} if cert['source']=='pair-mod3' else set())


def double_ring(t):
    return [tuple(18*((i+int((v,k) in [(6,0),(17,6)]))%t)+v for v in r)
            for i in range(t) for k,r in enumerate(BLOCK)]


def test_pairs():
    marks=[11,29,47,65]
    weights={1:-1,2:1,9:1,10:-1,11:1,12:-1,14:2,15:-1,16:-2,17:2}
    rng=random.Random(501)
    for rr in (ring(4),ring(6),double_ring(4)):
        n=len(rr)
        if rr==double_ring(4):
            assert [len(k) for k,js,b in row_regions(rr,marks)]==[72]
            good=[s for s in parity_solutions(rr,n) if valid(rr,s)]
            assert len(good)==2 and all(all(s>>v&1 for v in marks) for s in good)
        for j in range(4):
            combo=Counter()
            for k,c in weights.items():
                for v in rr[18*j+k]:
                    combo[v-18*j]+=c
            assert sum(weights.values())==1
            assert {k:v for k,v in combo.items() if v}=={14:3,11:1,9:-1}
        for rep in range(4):
            perm=list(range(n))
            rng.shuffle(perm)
            shuffled=[tuple(perm[v] for v in rng.sample(r,3)) for r in rr]
            rng.shuffle(shuffled)
            for j in marks:
                cert=pair_certificate(shuffled,[perm[j]])
                assert cert and cert['source']=='pair-mod3' and cert['value']==1
                verify_pair(shuffled,[perm[j]],cert)
    print('48 independent ternary row certificates verified on 12 scrambled graphs.')


def ternary_pins(rows):
    """Project the ternary affine space to directions of individual coordinates.
    Group proportional directions and intersect the allowed values in F3.
    None is a proof of infeasibility. No Boolean solutions are discarded.
    """
    basis={}
    live={v for r in rows for v in r}
    def add(a,b,f):
        for v,c in b.items():
            w=(a.get(v,0)+f*c)%3
            if w:
                a[v]=w
            else:
                a.pop(v,None)
    for r in rows:
        vec=dict.fromkeys(r,1)
        rhs=1
        while vec:
            lead=min(vec)
            k=vec[lead]
            if lead not in basis:
                basis[lead]=({j:(w*k)%3 for j,w in vec.items() if j!=lead},(k*rhs)%3)
                break
            v,c=basis[lead]
            del vec[lead]
            add(vec,v,-k)
            rhs=(rhs-k*c)%3
        else:
            if rhs:
                return None
    affine={}
    groups=defaultdict(list)
    fixed={}
    for v in sorted(live,reverse=True):
        if v not in basis:
            vec,c={v:1},0
        else:
            co,c=basis[v]
            vec={}
            for u,k in co.items():
                a,b=affine[u]
                add(vec,a,-k)
                c=(c-k*b)%3
        affine[v]=(vec,c)
        if not vec:
            if c==2:
                return None
            fixed[v]=c
        else:
            k=vec[min(vec)]
            key=tuple(sorted((j,(w*k)%3) for j,w in vec.items()))
            groups[key].append((v,k,c))
    for group in groups.values():
        legal={0,1,2}-{((2-c)*k)%3 for v,k,c in group}
        if not legal:
            return None
        if len(legal)==1:
            t=next(iter(legal))
            for v,k,c in group:
                fixed[v]=(k*t+c)%3
    return fixed


def predict_by_propagation(rows,marks):
    """Polynomial-time partial predictor. Can abstain."""
    forced=ternary_pins(rows)
    if forced is None:
        return dict(position=0,value=0,source='empty-directions')
    for j,m in enumerate(marks):
        possible=[b for b in (0,1) if forced.get(m,b)==b and
                  reduce_pins(rows,{**forced,m:b})[0] is not None]
        if len(possible)<2:
            return dict(position=j,value=min(possible,default=0),
                        source='propagation' if possible else 'empty-propagation',
                        forced=len(forced))
    return None


def chain(length,index=15):
    """Produce the connected chain in the note, together with a test-only
    dictionary from cubic columns to the signed logical variables."""
    assert length>=1 and 0<=index<=15
    raw=[('s0','S')]
    for j in range(4):
        m,M,h,k=(f'{x}{j}' for x in ('m','M','h','k'))
        raw.extend([(m,M),(M,h,'S'),(f's{length}',k,M)])
    for i in range(length):
        x,y,p,P,q,Q0,r,R,u,U,h,w=(f'{c}_{i}' for c in 'xypPqQrRuUhw')
        raw.extend([(x,y,P),(p,P),(p,x,Q0),(q,Q0),(q,y,R),(r,R),
                    (r,y,U),(u,U),(f's{i}',h,w),(f's{i+1}',u,w)])
    rr,first,proto=cubic_copy(raw)
    marks=[first[('m' if (index>>j)&1 else 'M')+str(j)] for j in range(4)]
    return rr,marks,proto


def cubic_copy(raw):
    """Triple each row, then use pairs to propagate bits to every incidence."""
    count=Counter(v for row in raw for v in row)
    free,proto,join,first={},[],[],{}
    for v,d in count.items():
        a=len(proto)
        first[v]=a
        proto.append((v,1))
        ends=[a]*3
        for _ in range(d-1):
            old=ends.pop()
            mid=len(proto)
            proto.extend([(v,-1),(v,1),(v,1)])
            join.extend([(old,mid),(mid,mid+1),(mid,mid+2)])
            ends += [mid+1]*2+[mid+2]*2
        free[v]=ends
    body=[tuple(free[v].pop() for v in row) for row in raw*3]
    assert not any(free.values())
    return join+body,first,proto


def lifts(length,proto,mword,gap):
    """Two assignments identical and Boolean outside one private block.
    The real assignment is doubled. The integer assignment can have negatives.
    mword describes logical m variables, before sign choices at the interface.
    """
    def build(scale):
        values={'S':0}
        for j in range(4):
            t=scale*((mword>>j)&1)
            for name in 'mhk':
                values[f'{name}{j}']=t
            values[f'M{j}']=scale-t
        for i in range(length+1):
            values[f's{i}']=scale*int(i<=gap)
        for i in range(length):
            if i==gap:
                x,y=(1,0) if scale==2 else (-1,1)
            else:
                x,y=0,0
            values[f'x_{i}']=x
            values[f'y_{i}']=y
            for name,val in zip('pqru',(x+y,2*x+y,2*x+2*y,2*x+3*y)):
                values[f'{name}_{i}']=val
                values[f'{name.upper()}_{i}']=scale-val
            values[f'h_{i}']=0
            values[f'w_{i}']=scale-values[f's{i}']
        return [values[v] if sign>0 else scale-values[v] for v,sign in proto]
    return build(2),build(1)


def test_chains():
    patterns=0
    rng=random.Random(274)
    for L,idx in [(1,15),(3,6),(8,9),(20,2),(80,13)]:
        rr,marks,proto=chain(L,idx)
        n=len(proto)
        assert len(pieces(rr))==1 and n==52*L+66 and len(rr)==69*L+87
        assert Counter(v for r in rr for v in r)==Counter({v:3 for v in range(n)})
        assert all(len(r)==len(set(r)) in (2,3) for r in rr)
        forced=ternary_pins(rr)
        assert forced is not None and not set(forced).intersection(marks)
        assert all(forced[v]==int(sign<0) for v,(name,sign) in enumerate(proto)
                   if name.startswith('u_'))
        if L<=3:
            assert pair_certificate(rr,marks) is None
        # A true Boolean witness with all states zero. Each m=1.
        orig={name:0 for name,sign in proto}
        orig['S']=1
        for j in range(4):
            orig[f'm{j}']=orig[f'k{j}']=1
        for i in range(L):
            for name in 'PQRUw':
                orig[f'{name}_{i}']=1
        good=[orig[name] if sign>0 else 1-orig[name] for name,sign in proto]
        assert all(sum(good[v] for v in r)==1 for r in rr)
        assert sum(good[v]<<j for j,v in enumerate(marks))==idx
        assert all(good[v]==b for v,b in forced.items())
        perm=list(range(n))
        rng.shuffle(perm)
        scr=[tuple(perm[v] for v in r) for r in rr]
        rng.shuffle(scr)
        signs=[]
        for m in marks:
            a=predict_by_propagation(scr,[perm[m]])
            assert a and a['source']=='propagation' and a['value']==good[m]
            signs.append(a['value'])
        assert sum(b<<j for j,b in enumerate(signs))==idx
        # For every gap and every marked word on the smaller systems, test
        # agreement on ALL columns outside the chosen private group.
        for gap in (range(L) if L<=20 else (0,39,79)):
            private={v for v,(name,_) in enumerate(proto) if name.endswith('_'+str(gap))}
            for word in range(16):
                real,integer=lifts(L,proto,word,gap)
                assert all(0<=a<=2 for a in real)
                assert all(sum(real[v] for v in r)==2 and sum(integer[v] for v in r)==1
                           for r in rr)
                assert all(real[v]==2*integer[v] for v in range(n) if v not in private)
                assert all(integer[m] in (0,1) for m in marks)
                assert sum(integer[m]<<j for j,m in enumerate(marks))==(word^15^idx)
                patterns+=1
        print(f'Chain L={L}, {n} columns: all four marked bits inferred, index {idx}.')
    print('Matched real/integer lift pairs:',patterns)


def padded_control():
    """Each of four marks is forced true by all signs on two shared bits."""
    names=['m'+str(j) for j in range(4)]+['a','b']
    rows=[(v,'-'+v) for v in names]
    for j in range(4):
        for s,t in product((False,True),repeat=2):
            lits=['-m'+str(j),'a' if s else '-a','b' if t else '-b']
            ids=[]
            for v in lits:
                selector='t'+str(len(rows))
                ids.append(selector)
                rows.append((selector,v,'u'+str(len(rows))))
            rows.append(tuple(ids))
    rr,first,proto=cubic_copy(rows)
    return rr,[first[v] for v in names[:4]],proto


def test_abstention():
    rr,marks,proto=padded_control()
    assert len(pieces(rr))==1 and not ternary_pins(rr)
    assert predict_by_propagation(rr,marks) is None
    for b in range(16):
        pins={m:b>>j&1 for j,m in enumerate(marks)}
        while True:
            rest,pp=reduce_pins(rr,pins)
            assert rest
            forced=ternary_pins(rest)
            assert forced is not None
            if not forced:
                break
            pins={**pp,**forced}
        assert not any(v in pp for v,(name,_) in enumerate(proto) if name in ('a','b'))
        # Now decide the actual cubic graph via the exact fallback.
        full=solve(rr,{m:b>>j&1 for j,m in enumerate(marks)})
        assert (full is not None)==(b==15)
    # Independent exhaustive enumeration of the six source bits.
    good=[]
    for z in product((0,1),repeat=6):
        if all(z[j] or z[4]^s or z[5]^t for j in range(4)
               for s,t in product((0,1),repeat=2)):
            good.append(z)
    assert len(good)==4 and all(all(z[:4]) for z in good)
    print(f'Abstention control: {len(proto)} columns, 16 fixed points, only index 15 is live.')


def main():
    if len(sys.argv)==1:
        if not __debug__:
            raise RuntimeError('Run tests with assertions enabled')
        test_examples()
        test_ring()
        test_pairs()
        test_chains()
        test_abstention()
        test_random()
        print('All checks passed.')
    elif sys.argv[1:]==['--json']:
        data=json.load(sys.stdin)
        rows=data['rows']
        if not all(isinstance(v,int) and 0<=v<3*len(rows) for r in rows for v in r):
            raise ValueError('Use compact IDs, 0 <= v < 3 times the number of rows')
        if 'marks' in data:
            if data.get('pins'):
                raise ValueError('marked mode expects an unpinned graph')
            marks=data['marks']
            if len(marks)!=4 or not set(marks)<={v for r in rows for v in r}:
                raise ValueError('supply four present IDs as marks')
            if not all(1<=len(r)<=3 and len(set(r))==len(r) for r in rows):
                raise ValueError('bad row')
            if data.get('pair_only',False):
                result=pair_certificate(rows,marks)
                if result is not None:
                    verify_pair(rows,marks,result)
                else:
                    result={'source':'abstain'}
            else:
                result=predict_by_propagation(rows,marks)
                if result is None and data.get('propagation_only',False):
                    result={'source':'abstain'}
                if result is None:
                    result=marked_bit(rows,marks,data.get('row_cap'))
        else:
            stats=Counter()
            pin={int(k):v for k,v in data.get('pins',{}).items()}
            if not set(pin)<={v for r in rows for v in r}:
                raise ValueError('pin must refer to an input column')
            assignment=solve(rows,pin,stats,priority=data.get('priority',()))
            result={'feasible':assignment is not None,'assignment':assignment,'stats':stats}
        print(json.dumps(result,sort_keys=True))
    else:
        raise SystemExit('Run tests with no arguments, or pass --json and supply a graph on stdin.')


if __name__=='__main__':
    main()
