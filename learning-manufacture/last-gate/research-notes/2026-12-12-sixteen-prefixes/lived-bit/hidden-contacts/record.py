"""M2, fixed singletons or adjacent pairs. FIRE=1, write=0. Python 3.10+."""
from collections import defaultdict
from itertools import count


def orders(blocks, bits):
    it = iter(bits)
    for block in blocks:
        if len(block) == 1 or next(it):
            yield from block
        else:
            yield from reversed(block)
    assert next(it, None) is None


def run(blocks, bits):
    full, flags = set(), []
    for lesson in orders(blocks, bits):
        fire = not full.isdisjoint(lesson)
        flags.append(int(fire))
        if not fire:
            full.update(lesson)
    return tuple(flags), frozenset(full)


def incidence(blocks):
    ports = defaultdict(list)
    for i, block in enumerate(blocks):
        assert len(block) in (1, 2)
        for j, lesson in enumerate(block):
            assert lesson and len(set(lesson)) == len(lesson)
            for p in lesson:
                ports[p].append((i,j))
                assert len(ports[p]) <= 2
    return ports


def leaks(blocks, visible):
    return {tuple(sorted(set(lesson)-set(visible)))
            for block in blocks for lesson in block
            if len(set(lesson)-set(visible)) == 2}


def clauses(blocks, flags, visible, parity=None):
    """Return CNF over just the orientation bits. Use signed, one-based literals."""
    ports = incidence(blocks)
    assert set(visible) <= ports.keys() and len(flags)==sum(map(len,blocks))
    cnf, writer, indices = [], {}, {}
    parity = {} if parity is None else parity

    def add(*terms):
        if any(t is True for t in terms):
            return
        s={t for t in terms if t is not False}
        if not any(-t in s for t in s):
            cnf.append(tuple(sorted(s)))

    def neg(w):
        return not w if type(w) is bool else -w

    k=0
    for i,block in enumerate(blocks):
        f=flags[k:k+len(block)]
        k+=len(block)
        if len(block)==2:
            indices[i]=len(indices)+1
        for j in range(len(block)):
            if len(set(f))==1:
                writer[i,j]=not f[0]
            else:
                writer[i,j]=indices[i] if f[j]==0 else -indices[i]

    # Exclusion at every port and exact OR at visible endpoints.
    for p,owners in ports.items():
        w=[writer[o] for o in owners]
        if len(w)==2:
            add(*map(neg,w))
        if p in visible:
            if visible[p]:
                add(*w)
            else:
                for t in w:
                    add(neg(t))

    def other(p,own):
        return next((o for o in ports[p] if o!=own),None)

    # Sum mod two cancels the shared lesson's writer bit.
    for (p,q),value in parity.items():
        own=min(set(ports[p]) & set(ports[q]))
        u,v=(writer.get(other(t,own),False) for t in (p,q))
        if value:
            v=neg(v)
        add(neg(u),v)
        add(u,neg(v))

    k=0
    for i,block in enumerate(blocks):
        for order in ((1,0) if len(block)==2 else (1,)):
            # Exclude this orientation unless each prescribed failure is blocked.
            guard=[] if len(block)==1 else [-indices[i] if order else indices[i]]
            for slot in range(len(block)):
                if not flags[k+slot]:
                    continue
                j=slot if order else 1-slot
                known=False
                candidates={}
                for p in block[j]:
                    o=other(p,(i,j))
                    if o is None or o[0]>i:
                        continue
                    if o[0]==i:
                        if slot==1 and not flags[k]:
                            known=True
                    elif p in visible:
                        if visible[p]:
                            known=True
                    else:
                        candidates[p]=writer[o]
                if known:
                    continue
                key=tuple(sorted(candidates))
                if key in parity:
                    if parity[key]:
                        continue
                    add(*guard,next(iter(candidates.values())))
                else:
                    add(*guard,*candidates.values())
        k+=len(block)
    return len(indices),cnf


def possible(n,cnf):
    """Iterative Kosaraju. Return all feasible values of the first orientation."""
    if any(len(c)>2 for c in cnf):
        raise ValueError('This observation has a clause of width above two')
    if any(not c for c in cnf):
        return set()
    def sat(value):
        graph={v:[] for i in range(1,n+1) for v in (i,-i)}
        rev={v:[] for v in graph}
        for c in cnf+[(1 if value else -1,)]:
            x,y=c[0],c[-1]
            for a,b in ((-x,y),(-y,x)):
                graph[a].append(b)
                rev[b].append(a)
        seen,finish=set(),[]
        for v in graph:
            stack=[(v,False)]
            while stack:
                a,done=stack.pop()
                if done:
                    finish.append(a)
                elif a not in seen:
                    seen.add(a)
                    stack.append((a,True))
                    stack.extend((b,False) for b in graph[a])
        comp={}
        for v in reversed(finish):
            stack=[v]
            while stack:
                a=stack.pop()
                if a not in comp:
                    comp[a]=v
                    stack.extend(rev[a])
        return all(comp[i]!=comp[-i] for i in range(1,n+1))
    assert n>=1
    return {x for x in (0,1) if sat(x)}


def board(n,gates,output):
    """Signed inputs, then signed-input OR gates. Positive output code means true."""
    demands=defaultdict(list)
    for j,(a,b) in enumerate(gates,n+1):
        assert 0<abs(a)<j and 0<abs(b)<j
        for pos,x in enumerate((a,b,-j)):
            demands[x].append((j,pos))
    assert 0<abs(output)<=n+len(gates)
    demands[output].append('accept')
    blocks,visible,wire,labels=[],{}, {}, []
    fresh=count().__next__
    for v in range(1,n+len(gates)+1):
        copies=max(3,len(demands[v]),len(demands[-v]))
        links=[fresh() for _ in range(copies)]
        visible.update(dict.fromkeys(links,1))
        for t in range(copies):
            h,p,q=fresh(),fresh(),fresh()
            visible[h]=1
            blocks.append(((h,links[t],p),(h,links[t-1],q)))
            labels.append(v)
            for signed,pin in ((v,p),(-v,q)):
                if t<len(demands[signed]):
                    wire[demands[signed][t]]=pin
    visible[wire['accept']]=1
    for j in range(n+1,n+len(gates)+1):
        a,b,c=(wire[j,i] for i in range(3))
        h=fresh()
        visible[h]=visible[c]=1
        blocks.append(((h,a,b),(h,c,fresh())))
        labels.append(j)
    flags=(0,1)*(len(blocks)-len(gates))+(1,0)*len(gates)
    return blocks,flags,visible,labels


def evaluate(inputs,gates,output):
    values=[None,*inputs]
    def get(x):
        return values[x] if x>0 else 1-values[-x]
    for a,b in gates:
        values.append(get(a)|get(b))
    return get(output),values
