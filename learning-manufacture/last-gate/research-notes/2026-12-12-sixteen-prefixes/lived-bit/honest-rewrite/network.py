"""Honest endpoint rewrites. The Net rule uses synchronous, topological reads."""
from itertools import combinations


def step(cells, g, lesson, C=2):
    out, f, k = list(g), [], 0
    for ports, threshold in cells:
        P = [k+i for i, (src, value) in enumerate(ports)
             if (value in lesson if src == 'x' else f[value])]
        on = bool(P) and sum(g[j] for j in P) >= threshold
        f.append(int(on))
        if not on:
            for j in P:
                out[j] = min(C, g[j]+1)
        k += len(ports)
    return tuple(out), tuple(out) != g, tuple(f)


def run(cells, g, lessons, read=step):
    for L in lessons:
        g = read(cells, g, L, 2)[0]
    return g


def subsets(lines):
    for k in range(len(lines)+1):
        for s in combinations(lines, k):
            yield frozenset(s)


def slots(n):
    return ('T','F') + tuple(str(v) for i in range(1,n+1) for v in (i,-i))


def compile_cnf(n, clauses):
    """Return the number of variable pairs and the required split sets."""
    E = set()
    for c in clauses:
        if len(c) > 3 or any(not 1 <= abs(v) <= n for v in c):
            raise ValueError(c)
    N = n
    for c in clauses:
        z = tuple(map(str,c))
        if len(c) <= 2:
            E.add(frozenset(('F',)+z))
        else:
            N += 1
            E.add(frozenset((z[0],z[1],str(N))))
            E.add(frozenset((str(-N),z[2],'F')))
    return N, E


def build(n, required, universal=False):
    """For universal=True the only use of required is in the training order."""
    data = slots(n)
    edges = [frozenset(s) for k in (1,2,3) for s in combinations(data,k)]
    assert set(required) <= set(edges)
    if not universal:
        edges = [e for e in edges if e in required]
    cells, targets, bit, depth = [], [], {}, []
    offset = 0

    def add(ports):
        nonlocal offset
        assert 1 <= len(ports) <= 3
        depth.append(1+max([depth[i] for kind,i in ports if kind=='c'] or [0]))
        cells.append((list(ports),1))
        offset += len(ports)
        return ('c',len(cells)-1)

    def guard(k):
        return add([('x',v+k) for v in 'abc'])

    common = guard('')
    optional = guard('*') if universal else common
    private = [guard(str(i)) for i in range(len(edges))] if universal else []

    def monitor(S, q, masks, length, goal, label=None):
        # q=1 has one extra data relay. Each stage has its own mask ports.
        signal = add([('x',v) for v in data if v in S])
        if q == 1:
            signal = add([signal])
        for j in range(length):
            if j == 0 and label is not None:
                bit[label] = offset
            targets.append((offset, int(j < goal[0]), int(j < goal[1])))
            signal = add([signal]+masks)

    for t in data:
        monitor({t},1,[common],2,(0,1),t)
    mandatory = [{'T','F'}]
    mandatory += [{'T','F',t} for t in data[2:]]
    mandatory += [{str(i),str(-i)} for i in range(1,n+1)]
    for S in mandatory:
        monitor(S,2,[common],3,(0,2))
    for i,S in enumerate(edges):
        masks = [optional,private[i]] if universal else [optional]
        monitor(S,2,masks,2,(0 if S in required else 2,2))
    assert max(depth) <= 4

    def lines(letters, tags):
        return frozenset(v+s for v in letters for s in tags)

    tags = ('','*') if universal else ('',)
    A, B = lines('abc',tags), lines('a',tags)
    W, U, V = [lines(v,tags) | set(data) for v in 'abc']
    tail = []
    if universal:
        for i,E in enumerate(edges):
            first = lines('abc',[str(i)])
            second = lines('a',[str(i)])
            tail.extend([first,second] if E in required else [second,first])
    tail += [W,U,V]
    if universal:
        for v in 'bc':
            tail.append(frozenset({'a',*data,*(v+str(i) for i in range(len(edges)))}))
    hx, hy = [A,B]+tail, [B,A]+tail
    assert len(set(hx)) == len(hx)
    X,Y = [1]*offset,[1]*offset
    for k,x,y in targets:
        X[k],Y[k] = x,y
    return cells, data, hx, hy, tuple(X), tuple(Y), bit


def largest_step(cells, g, goal, controls, cap=2):
    """Greatest input reaching goal in one read, or None, for g strictly below cap."""
    assert all(0 <= z < cap for z in g)
    if any(y-x not in (0,1) for x,y in zip(g,goal)):
        return None
    cones, req, k = [], [], 0
    for ports,threshold in cells:
        P = [{v} if t=='x' else cones[v] for t,v in ports]
        D = {j for j in range(len(P)) if goal[k+j] > g[k+j]}
        cones.append(set() if D else set().union(*P))
        req.append((k,P,D,threshold))
        k += len(P)
    active = set(controls)
    while True:
        bad = set()
        for k,P,D,t in req:
            on = {i for i,R in enumerate(P) if not R.isdisjoint(active)}
            if D:
                if not D <= on or sum(g[k+i] for i in D) >= t:
                    return None
                remove = on-D
            elif on and sum(g[k+i] for i in on) < t:
                remove = on
            else:
                continue
            for i in remove:
                bad.update(P[i] & active)
        if not bad:
            assert step(cells,g,active,cap)[0] == goal
            return frozenset(active)
        active -= bad
