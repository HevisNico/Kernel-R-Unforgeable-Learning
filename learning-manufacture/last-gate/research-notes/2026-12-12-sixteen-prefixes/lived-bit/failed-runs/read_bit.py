"""Decide a forced bit when a minimum cut admits a definite value on its two rails."""
from collections import deque
from itertools import combinations


def learn(n, holes):
    """Use a supplied one-hole target as zero. Only the total count is observed."""
    def value(indices):
        return holes(tuple(int(i in indices) for i in range(n))) - 1
    base = value(())
    a = [value((i,))-base for i in range(n)]
    b = {(i,j):value((i,j))-base-a[i]-a[j] for i,j in combinations(range(n),2)}
    return base,a,{k:v for k,v in b.items() if v}


def evaluate(q,x):
    c,a,b = q
    return c+sum(t*v for t,v in zip(a,x))+sum(t*x[i]*x[j] for (i,j),t in b.items())


def expand(q):
    """Return a constant, linear coefficients and nonpositive quadratic terms of 2Q."""
    c,a,b = q
    N = len(a)
    linear = a[:]+[-v for v in a]
    const = 2*c+sum(a)
    pair = {}
    for (i,j),t in b.items():
        if t < 0:
            const += t
            linear[i+N] -= t
            linear[j+N] -= t
            pair[i,j] = pair[i+N,j+N] = t
        else:
            linear[i] += t
            linear[j] += t
            pair[i,j+N] = pair[j,i+N] = -t
    return const,linear,pair


def cut(poly, fixed):
    """Minimum via directed integer capacities and shortest augmenting paths."""
    k,a,b = poly
    a = a[:]
    s,t = len(a),len(a)+1
    adj = [dict() for _ in range(t+1)]
    def add(i,j,c):
        if c:
            assert c>0
            adj[i][j] = adj[i].get(j,0)+c
            adj[j].setdefault(i,0)
    for (i,j),w in b.items():
        add(i,j,-w)
        a[i] += w
    for i,w in enumerate(a):
        if w<0:
            k += w
            add(s,i,-w)
        else:
            add(i,t,w)
    inf = 1+sum(sum(d.values()) for d in adj)
    for i,v in fixed.items():
        if v:
            add(s,i,inf)
        else:
            add(i,t,inf)
    while True:
        prev = {s:None}
        todo = deque([s])
        while todo and t not in prev:
            i = todo.popleft()
            for j,w in adj[i].items():
                if w and j not in prev:
                    prev[j] = i
                    todo.append(j)
        if t not in prev:
            r = tuple(int(i in prev) for i in range(s))
            assert all(r[j]==v for j,v in fixed.items()) and evaluate(poly,r)==k
            return k,r
        v,delta = t,inf
        while v!=s:
            u = prev[v]
            delta = min(delta,adj[u][v])
            v = u
        k += delta
        v = t
        while v!=s:
            u = prev[v]
            adj[u][v] -= delta
            adj[v][u] += delta
            v = u


def decide(q, mark=0):
    """Returns the three doubled minima and the certified orientation, or None."""
    n = len(q[1])
    poly = expand(q)
    lo = cut(poly,{})[0]
    pinned = tuple(cut(poly,{mark:b,n+mark:1-b})[0] for b in (0,1))
    by_pasting = [b for b in (0,1) if pinned[b]==lo]
    if len(by_pasting)==1:
        return (lo,)+pinned,by_pasting[0]
    if (pinned[0]>0) != (pinned[1]>0):
        return (lo,)+pinned,int(pinned[0]>0)
    return (lo,)+pinned,None


def pin(q,i,v):
    """Substitute one value, then compact the remaining variable indices."""
    c,A,B=q
    a = A[:]
    c += v*a[i]
    pairs = {}
    for (j,k),w in B.items():
        if j==i:
            a[k] += v*w
        elif k==i:
            a[j] += v*w
        else:
            pairs[j-(j>i),k-(k>i)] = w
    del a[i]
    return c,a,pairs


def propagate(q,mark=0):
    """Keep the original promise only for the mark. Other coordinates may be optional."""
    labels = list(range(len(q[1])))
    trace = []
    while True:
        poly = expand(q)
        n = len(labels)
        lo = cut(poly,{})[0]
        for j in [mark]+[v for v in labels if v!=mark]:
            i = labels.index(j)
            M = [cut(poly,{i:b,n+i:1-b})[0] for b in (0,1)]
            values = [b for b in (0,1) if M[b]==lo]
            if not values:
                values = [b for b in (0,1) if M[b]<=0]
                if len(values)!=1:
                    continue
            v=values[0]
            trace.append((j+1,(lo,*M),v))
            if j==mark:
                return v,trace
            q = pin(q,i,v)
            labels.pop(i)
            break
        else:
            return None,trace


def exact(q):
    """Return one assignment with cost zero, or None. Assumes Q is nonnegative on bits."""
    stats = {'nodes':0, 'splits':0, 'depth':0}
    def solve(q,depth):
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'],depth)
        pending = []
        while q[1]:
            n = len(q[1])
            P = expand(q)
            lo = cut(P,{})[0]
            if lo>0:
                return None
            for i in range(n):
                vals = [cut(P,{i:b,n+i:1-b})[0] for b in (0,1)]
                if min(vals)>0:
                    return None
                if lo in vals or max(vals)>0:
                    v = int(vals[1]<vals[0])
                    pending.append((i,v))
                    q = pin(q,i,v)
                    break
            else:
                assert lo<0
                stats['splits'] += 1
                for v in (0,1):
                    r = solve(pin(q,0,v),depth+1)
                    if r is not None:
                        r.insert(0,v)
                        break
                else:
                    return None
                break
        else:
            if q[0]!=0:
                return None
            r = []
        for i,v in reversed(pending):
            r.insert(i,v)
        return r
    answer = solve(q,0)
    if answer is not None:
        assert evaluate(q,answer)==0
    return answer,stats
