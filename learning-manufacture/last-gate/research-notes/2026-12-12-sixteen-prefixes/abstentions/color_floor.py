"""Polynomial lower bounds on colors from the public incompatibility graph."""

def independent_parts(g):
    # Connected components of the complement. Colors cannot be shared across them.
    unseen = set(g)
    while unseen:
        v = min(unseen)
        unseen.remove(v)
        stack = [v]
        for x in stack:
            more = sorted(unseen - g[x])
            stack.extend(more)
            unseen.difference_update(more)
        yield set(stack)

def induced(g, S):
    return {x:g[x] & S for x in S}

def elementary(g):
    if not g:
        return 0
    if not any(g.values()):
        return 1
    side = {}
    for x in sorted(g):
        if x in side:
            continue
        side[x] = 0
        q = [x]
        for u in q:
            for v in g[u]:
                if v not in side:
                    side[v] = 1 - side[u]
                    q.append(v)
                elif side[v] == side[u]:
                    return 3
    return 2

def color_floor(graph):
    """No color solution supplied. Charge each disjoint part once.

    For apex a, T = V minus a and its neighbors. Each t in T must have
    a proxy p in N(a) adjacent to every T-neighbor of t. Vertices of T
    with color(a) form an independent set. Simultaneously changing them
    to their proxies' colors gives a coloring of T omitting color(a).
    """
    g = {x:set(adj) for x,adj in graph.items()}
    if any(x in ns or any(x not in g.get(y,()) for y in ns) for x,ns in g.items()):
        raise ValueError("expected a simple undirected graph")
    stack = [g]
    proof = []
    total = 0
    while stack:
        H = stack.pop()
        parts = list(independent_parts(H))
        if len(parts) > 1:
            stack.extend(induced(H, part) for part in parts)
            continue
        base = elementary(H)
        best = None
        for a in sorted(H):
            if not H[a]:
                continue
            T = set(H) - H[a] - {a}
            if len(T) < base:
                continue
            proxy = {}
            for v in sorted(T):
                p = next((p for p in sorted(H[a]) if H[v] & T <= H[p]), None)
                if p is None:
                    break
                proxy[v] = p
            if len(proxy) == len(T):
                J = induced(H,T)
                score = (elementary(J), len(T))
                if best is None or score > best[0]:
                    best = score, J, a, proxy
        if best and best[0][0]+1 >= base:
            _, J, a, proxy = best
            proof.append(dict(vertices=sorted(H), apex=a, proxy=sorted(proxy.items())))
            total += 1
            stack.append(J)
        else:
            total += base
            proof.append(dict(vertices=sorted(H), elementary=base))
    return total, proof
