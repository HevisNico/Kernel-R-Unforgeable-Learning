"""Exact projection across a one-variable separator, with a work limit."""
from collections import defaultdict, Counter


def biconnected(rows):
    # Tarjan's algorithm on the primal graph. Non-recursive for long chains.
    adj = defaultdict(set)
    for c in rows:
        names = set(map(abs,c))
        for t in names:
            adj[t].update(names-{t})
    depth, low, stack, blocks = {}, {}, [], []
    for r in sorted(adj):
        if r in depth:
            continue
        depth[r]=low[r]=0
        todo = [(r, None, iter(sorted(adj[r])))]
        while todo:
            u,par,nbrs=todo[-1]
            v=next(nbrs, None)
            if v is not None:
                if v not in depth:
                    low[v]=depth[v]=depth[u]+1
                    stack.append((u,v))
                    todo.append((v,u,iter(sorted(adj[v]))))
                elif v!=par and depth[v]<depth[u]:
                    low[u]=min(low[u],depth[v])
                    stack.append((u,v))
            else:
                todo.pop()
                if par is not None:
                    low[par]=min(low[par],low[u])
                    if low[u]>=depth[par]:
                        part=set()
                        while True:
                            edge=stack.pop()
                            part.update(edge)
                            if edge==(par,u):
                                break
                        blocks.append(part)
    return blocks


def decide(rows, pin, limit):
    """Bit-mask DPLL on a local component. Return None on budget exhaustion."""
    names=sorted({abs(t) for c in rows for t in c})
    pos={k:1<<i for i,k in enumerate(names)}
    bits=[]
    counts=Counter()
    for c in rows:
        mask=sum(pos[abs(t)] for t in c)
        fail=sum(pos[-t] for t in c if t<0)
        bits.append((mask,fail))
        counts.update(map(abs,c))
    order=sorted(names,key=lambda t:(-counts[t],t))
    todo=[(pos[abs(pin)],pos[abs(pin)] if pin>0 else 0)]
    visited=0
    while todo:
        if visited==limit:
            return None,visited
        visited+=1
        fixed,value=todo.pop()
        while True:
            start=fixed
            live=0
            for mask,fail in bits:
                if fixed & mask & (value ^ fail):
                    continue
                free=mask & ~fixed
                if not free:
                    break
                if free & (free-1)==0:
                    fixed |= free
                    value |= free & ~fail
                live |= free
            else:
                if start!=fixed:
                    continue
                if not live:
                    return True,visited
                t=next(pos[u] for u in order if pos[u] & live)
                todo.extend([(fixed|t,value|t),(fixed|t,value)])
            break
    return False,visited


def leaf_units(rows,limit):
    """Only learn pins by exhausting the opposite branch on a named subformula."""
    blocks=biconnected(rows)
    freq=Counter(t for part in blocks for t in part)
    by_var=defaultdict(set)
    for c in rows:
        for t in c:
            by_var[abs(t)].add(c)
    units=set()
    stats=Counter()
    for part in blocks:
        if len(part)<4:
            continue
        frontier=[k for k in part if freq[k]>1 or k<=4]
        if len(frontier)!=1:
            continue
        t=frontier[0]
        local=sorted({c for v in part-{t} for c in by_var[v]
                      if all(abs(w) in part for w in c)})
        for pin in (t,-t):
            result,nodes=fast_decide(local,pin,limit)
            stats["nodes"]+=nodes
            if result is False:
                units.add(-pin)
                stats["refutations"]+=1
            if result is None:
                stats["unfinished"]+=1
    return units,dict(stats)
def fast_decide(rows,pin,limit):
    """Same decision rule with one integer bit per clause for each width."""
    index=defaultdict(int)
    width=[0,0,0,0]
    for i,c in enumerate(rows):
        width[len(c)] |= 1<<i
        for t in c:
            index[t] |= 1<<i
    if width[0]:
        return False,0
    order=sorted({abs(t) for t in index},
                 key=lambda t:(-(index[t]|index[-t]).bit_count(),t))
    if abs(pin) not in order:
        raise ValueError("Absent variable")
    stack=[(width[1],width[2],width[3],frozenset(),pin)]
    visited=0
    while stack:
        if visited==limit:
            return None,visited
        visited+=1
        a,b,c,locked,t=stack.pop()
        used=set(locked)
        while True:
            used.add(abs(t))
            lose,win = index[-t],index[t]
            if a & lose:
                break
            same=~(lose|win)
            a,b,c=(a&same)|(b&lose),(b&same)|(c&lose),c&same
            if a:
                clause=rows[(a & -a).bit_length()-1]
                t=next(l for l in clause if abs(l) not in used)
                continue
            if not (b|c):
                return True,visited
            live=b or c
            v=next(v for v in order if v not in used and live & (index[v]|index[-v]))
            fixed=frozenset(used)
            stack.extend([(a,b,c,fixed,-v),(a,b,c,fixed,v)])
            break
    return False,visited


def strip_free_pieces(rows,limit):
    """Forget low-degree components only after proving full boundary projection."""
    incident=defaultdict(list)
    for c in rows:
        for t in c:
            incident[abs(t)].append(c)
    low={v for v,cs in incident.items() if v>4 and len(cs)<=3}
    pending=set(low)
    remove=set()
    stats=Counter()
    while pending:
        start=pending.pop()
        todo=[start]
        block=set()
        boundary=set()
        for v in todo:
            for c in incident[v]:
                if c in block:
                    continue
                block.add(c)
                for t in map(abs,c):
                    if t in pending:
                        pending.remove(t)
                        todo.append(t)
                    elif t not in low:
                        boundary.add(t)
        if len(boundary)!=2:
            continue
        a,b=sorted(boundary)
        local=sorted(block)
        for u,w in ((a,b),(a,-b),(-a,b),(-a,-b)):
            ok,steps=fast_decide(local+[(w,)],u,limit)
            stats["boundary_nodes"]+=steps
            if ok is not True:
                break
        else:
            remove.update(block)
            stats["free_pieces"]+=1
    return rows-remove,dict(stats)
