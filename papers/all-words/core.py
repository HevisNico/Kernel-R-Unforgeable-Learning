#!/usr/bin/env python3
"""Finite check of the verifier-dependent base graph, using Python 3.10+.

The sample uses a cubic ladder and a subdivided claw with three terminals.
It checks the graph construction only. It does not test the asymptotic
expansion estimates, build the physical host or evaluate the promise.
"""

from collections import Counter, deque
from itertools import pairwise, product


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v and v not in adj[u], "simple")
        adj[u].add(v)
        adj[v].add(u)
    check(all(len(row) == 3 for row in adj), "cubic")
    return adj


def connected(adj, vertices):
    seen = {min(vertices)}
    queue = deque(seen)
    while queue:
        new = (adj[queue.popleft()] & vertices) - seen
        seen.update(new)
        queue.extend(new)
    return seen == vertices


def completion():
    # Block 0 is the dummy, block 1 the branch, block 4 the output terminal.
    links = [(1, 5+2*i, 6+2*i, 2+i) for i in range(3)]
    f = 11
    edges = [edge for path in links for edge in pairwise(path)]
    degree = Counter(v for edge in edges for v in edge)
    sockets = [v for v in range(f) for _ in range(3-degree[v])]
    roots = range(f, f+24)
    base = [(a+i, a+(i+1) % 12) for a in (f, f+12) for i in range(12)]
    base += [(v, v+12) for v in roots[:12]]
    graph(len(roots), [(u-f, v-f) for u, v in base])
    check(len(sockets) <= len(base), "enough distinct core edges")
    for i, v in enumerate(sockets):
        a, b = base[i]
        w = roots.stop+i
        edges.extend([(a, w), (w, b), (v, w)])
    links[-1] += (roots.stop+sockets.index(4),)
    edges.extend(base[len(sockets):])
    adj = graph(roots.stop+len(sockets), edges)

    owner = {v: v for v in roots}
    depth = dict.fromkeys(roots, 0)
    queue = deque(roots)
    while queue:
        u = queue.popleft()
        for v in sorted(adj[u]):
            if v not in owner:
                owner[v], depth[v] = owner[u], depth[u]+1
                queue.append(v)
    check(len(owner) == len(adj) and max(depth.values()) <= 3, "root distances")
    for r in roots:
        fiber = {v for v in owner if owner[v] == r}
        check(connected(adj, fiber) and len(fiber) <= 22, "root fiber")
    quotient = {frozenset((owner[u], owner[v])) for u, v in edges}
    check(all(frozenset(e) in quotient for e in base), "core after contraction")
    print(f"D has {len(adj)} vertices and {len(roots)} roots. All core edges survive.")
    return adj, f, links


def blocks(adj, f):
    n = 18*len(adj)
    edges = [(i, (i+1) % n) for i in range(n)]
    # In zero-based numbering the odd positions in the paper have even indices.
    pairs = {}
    for u, row in enumerate(adj):
        a = 18*u
        edges.extend((a+i, a+i+3) for i in (6, 7, 8, 12, 13, 14))
        for i, v in enumerate(sorted(row)):
            pairs[u, v] = a+2*i
    edges.extend((pairs[u, v], pairs[v, u]+1) for u, v in pairs)
    base = graph(n, edges)
    check(all((u-v) % 2 for u, v in edges), "bipartite")
    core = set(range(18*f, n))
    check(2*len(core) > n and connected(base, core), "connected majority")
    boundary = sum((u in core) != (v in core) for u, v in edges)
    # Two cycle edges and two chords per socket cross between the two runs.
    sockets = sum(len(adj[u] - set(range(f))) for u in range(f))
    check(boundary == 2+2*sockets <= 3*(n-len(core)), "core boundary")
    print(f"B has {n} vertices. The core has {len(core)} vertices and boundary {boundary}.")
    return base, core, pairs


def routing(links, base, core, pairs):
    steps = [e for link in links for e in pairwise(link)]
    count = 0
    for choice in product((0, 1), repeat=len(steps)):
        contacts = {v: [] for link in links for v in link}
        for (u, v), bit in zip(steps, choice):
            contacts[u].append(pairs[u, v]+bit)
            contacts[v].append(pairs[v, u]+1-bit)
        paths = []
        for link in links:
            path = []
            for v in link:
                points = contacts[v]
                a, b = points[0], points[-1]
                if v == 1:
                    a, b = sorted(points)[1], points[len(paths)]
                step = 1 if a <= b else -1
                path.extend(range(a, b+step, step))
            check(len(path) >= 4 and len(set(path)) == len(path), "simple long link")
            check(all(v in base[u] for u, v in pairwise(path)), "path edges")
            check(12 not in path, "avoids the charge")
            for other in paths:
                check(path[0] == other[0] and set(path) & set(other) == {path[0]},
                      "only the median is shared")
            paths.append(path)
        check(all(core.isdisjoint(p) for p in paths[:2]), "two surplus terminals")
        check(core.isdisjoint(paths[2][:-1]) and paths[2][-1] in core, "output edge")
        count += 1
    print(f"Checked all {count} chord choices for the three links and the output edge.")


if __name__ == "__main__":
    adj, f, links = completion()
    routing(links, *blocks(adj, f))
