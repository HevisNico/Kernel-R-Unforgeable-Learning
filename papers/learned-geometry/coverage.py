#!/usr/bin/env python3
"""Exact finite controls for cycle coverage, peeling and matching deletion.

Python 3.10+, standard library. The substrate is a simple labelled cycle
plus a disjoint perfect matching of non-cycle edges. Retention can remove
any matching edges. Boundaries count undirected edges. A peeled set W is
the union of an initial segment of the removals, including the full run.
"""
from collections import deque
from fractions import Fraction as Q
from functools import cache
from math import lcm


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s


def matchings(n, free):
    if not free:
        yield ()
        return
    x = free & -free
    i = x.bit_length()-1
    for j in range(i+2, n):
        y = 1 << j
        if free & y and j-i != n-1:
            for other in matchings(n, free ^ x ^ y):
                yield (x | y,) + other


def retained_subsets(m):
    for mask in range(1 << len(m)):
        yield tuple(e for j, e in enumerate(m) if mask >> j & 1)


def cycle(n):
    return tuple((1 << i) | (1 << ((i+1) % n)) for i in range(n))


def grow(s, r, n):
    full = (1 << n)-1
    for _ in range(r):
        s |= ((s << 1) & full) | (s >> 1) | ((s & 1) << (n-1)) | (s >> (n-1))
    return s


def graph(n, m):
    """Direct tables of induced edge counts and connected subsets."""
    edges = cycle(n)+m
    N = 1 << n
    nbr = [sum(e ^ (1 << i) for e in edges if e >> i & 1) for i in range(n)]
    inside = [0]*N
    connected = [False]*N
    girth = n
    for u in range(1,N):
        x = u & -u
        inside[u] = inside[u ^ x]+(nbr[x.bit_length()-1] & u).bit_count()
        if inside[u] >= u.bit_count():
            girth = min(girth, u.bit_count())
        todo, seen = x, x
        while todo:
            y = todo & -todo
            new = nbr[y.bit_length()-1] & u & ~seen
            todo = (todo ^ y) | new
            seen |= new
        connected[u] = seen == u
    return inside, connected, girth


def peel_and_witness(n, m, stats):
    """Enumerate all remainder states and transitions, with no grid of a's.

    The value best[k][u] is the least possible largest boundary/size ratio
    along any legal sequence ending at u, ignoring the strict cut-off a.
    Thus a nonempty prefix ending at u exists exactly when a > best[k][u].
    Testing the continuous inequalities at that infimum covers every a.
    Scale all ratios by lcm(1,...,n) for integer comparisons.
    """
    inside, connected, girth = graph(n,m)
    full = (1 << n)-1
    D = lcm(*range(1,n+1))
    unit = [0]+[D//i for i in range(1,n+1)]
    big = 4*D
    best = [[big]*(full+1) for _ in range(girth)]
    for row in best:
        row[full] = 0
    marked = sum(m)
    balls = [grow(marked,r,n) for r in range(n//2+1)]
    for u in range(full,0,-1):
        direct = [big]*(n+1)
        by_component = [big]*(n+1)
        for f in subsets(u):
            v = u ^ f
            t = f.bit_count()
            score = (inside[u]-inside[f]-inside[v])*unit[t]
            direct[t] = min(direct[t],score)
            if connected[f]:
                by_component[t] = min(by_component[t],score)
                for k in range(t,girth):
                    best[k][v] = min(best[k][v],max(best[k][u],score))
        for k in range(1,n+1):
            direct[k] = min(direct[k],direct[k-1])
            by_component[k] = min(by_component[k],by_component[k-1])
            check(direct[k] == by_component[k], "connected reduction",u,k)
            if k < girth and best[k][u] < direct[k]:
                stats["terminal"] += 1
        # K = 2R+1 is the weakest witness requirement for each R.
        # K >= n excludes nonempty witnesses at positive a.
        for r, ball in enumerate(balls):
            k = 2*r+1
            if k < n and direct[k]*k > 2*D:
                check(not u & ~ball, "witness escaped",n,m,u,r)
                stats["witness"] += 1
                stats["proper"] += int(ball != full)

    # Girth of the retained graph suffices, hence also the stronger
    # substrate-girth hypothesis for every completion of this matching.
    for k in range(1,girth):
        for u in range(full):
            w = full ^ u
            t = w.bit_count()
            hits = (marked & w).bit_count()
            boundary = inside[full]-inside[w]-inside[u]
            cost = best[k][u]*t
            check(best[k][u] < big, "unreachable state")
            check(hits*D <= 2*cost and boundary*D <= cost, "peel",n,m,k,w)
            # A connected peeled forest with h marked vertices has h+2
            # original outgoing edges. Crossing edges are charged once.
            check((hits+boundary+2*((t+k-1)//k))*D <= 2*cost, "joint budget")
            stats["prefix"] += 1
            for r, ball in enumerate(balls):
                far = n-ball.bit_count()
                near_inside = (w & ball).bit_count()
                check(near_inside <= (2*r+1)*hits + r*boundary, "cycle cover")
                check(D*t-(6*r+2)*cost <= D*far, "coverage")
                check(D*t-(4*r+2)*cost <= D*(t-near_inside), "stronger coverage")
                stats["cover"] += 1


@cache
def distances(n,r):
    """Direct cycle distances for all targets, independent of grow()."""
    out = []
    for target in range(1 << n):
        neighborhood = 0
        for i in range(n):
            if target >> i & 1:
                for j in range(n):
                    if min((i-j)%n,(j-i)%n) <= r:
                        neighborhood |= 1 << j
        check(neighborhood == grow(target,r,n), "cycle distance calculation")
        out.append((target.bit_count(),neighborhood))
    return out


def deletions(n, m, stats):
    """For every deletion budget compare direct optimization with site costs.

    A target set S is entirely far after deletion iff every retained edge
    touching the cycle R-neighborhood of S has been deleted.
    """
    for r in range(n//2+1):
        left, right = [0]*(len(m)+1), [0]*(len(m)+1)
        for kept in retained_subsets(m):
            deleted = len(m)-len(kept)
            left[deleted] = max(left[deleted],n-grow(sum(kept),r,n).bit_count())
        for size, neighborhood in distances(n,r):
            cost = sum(bool(e & neighborhood) for e in m)
            right[cost] = max(right[cost],size)
        for k in range(len(m)+1):
            if k:
                left[k] = max(left[k],left[k-1])
                right[k] = max(right[k],right[k-1])
            check(left[k] == right[k], "deletion duality",n,m,r,k)
            stats["delete"] += 1


def exhaustive():
    stats = dict.fromkeys(("prefix","terminal","cover","witness","proper","delete"),0)
    for n in (4,6,8):
        substrates = list(matchings(n,(1 << n)-1))
        graphs = {s for m in substrates for s in retained_subsets(m)}
        for m in sorted(graphs):
            peel_and_witness(n,m,stats)
            deletions(n,m,stats)
        print(f"n={n}: {len(substrates)} substrates, {len(graphs)} distinct retained graphs.")
    print(f"Peeling: {stats['prefix']} nonempty prefix states, {stats['cover']} radius tests.")
    print(f"Nonempty terminal states: {stats['terminal']}. Witness tests: {stats['witness']}, "
          f"including {stats['proper']} in proper neighborhoods.")
    print(f"Exact finite deletion profiles: {stats['delete']} budget-radius entries.")


def large_girth():
    """Check all retained subsets of one cubic 30-cycle for a fixed prefix."""
    n = 30
    shifts = (-13,-9,7,-7,9,13)
    partner = [(i+shifts[i%6]) % n for i in range(n)]
    check(all(partner[partner[i]] == i and partner[i] != i for i in range(n)))
    m = tuple((1<<i) | (1<<j) for i,j in enumerate(partner) if i<j)
    adj = [{(i-1)%n,(i+1)%n,partner[i]} for i in range(n)]
    girth = n
    for source in range(n):
        dist = {source:0}
        parent = {source:None}
        queue = deque([source])
        while queue:
            x = queue.popleft()
            for y in adj[x]:
                if y not in dist:
                    parent[y], dist[y] = x, dist[x]+1
                    queue.append(y)
                elif parent[x] != y:
                    girth = min(girth,dist[x]+dist[y]+1)
    check(girth == 8)
    # K=7, a=4/9, R=0. Try the initial seven consecutive sites.
    w = (1 << 7)-1
    legal = marked = 0
    for kept in retained_subsets(m):
        d = sum(bool(e & w and e & ~w) for e in cycle(n)+kept)
        if 9*d < 4*7:
            hits = (sum(kept) & w).bit_count()
            legal += 1
            marked += bool(hits)
            check(9*hits <= 8*7 and 7 <= 9*(n-2*len(kept)))
    check(marked > 0)
    print(f"Girth 8, n=30: {legal} legal positive-coefficient first peels, "
          f"{marked} containing a retained endpoint.")


def sparse_family():
    """Positive coefficients at R>0 without materializing giant graphs.

    On a cycle of n sites mark each K-th site and pair it with its antipode.
    A cycle using a chord traverses at least K cycle edges before the next
    chord. Each consecutive K-block contains one mark and has boundary 3.
    Peeling every block is legal in every order. The balls are disjoint.

    A cubic completion of girth > K exists by a switch. Add pairs at
    distance >= K greedily until the remaining free vertices have pairwise
    distance < K. At most B = 1+3*(2**(K-1)-1) remain. For free x,y choose
    an added matching edge uv outside both radius-(K-1) balls. There are
    more than 2B added edges. Replace uv by xu and yv. A short new cycle
    using both would need a short alternate u-v path or short crossed
    distances, both excluded. Repeat until all vertices are matched.
    """
    for r in (1,2,3):
        k = 4*(6*r+3)
        n = k*(1 << k)
        marks = n//k
        B = 1+3*((1 << (k-1))-1)
        check((n-B)//2 - marks//2 > 2*B and marks % 2 == 0)
        a = Q(1,6*r+3)
        far = n-marks*(2*r+1)
        check(2*r+1 < k and 3 < a*k and marks < 2*a*n)
        check(0 < (1-(6*r+2)*a)*n <= (1-(4*r+2)*a)*n <= far)
        print(f"Spaced antipodal pairs: R={r}, K={k}, a={a}, W=all, far fraction {Q(far,n)}.")


def omitted_hypotheses():
    # A proper six-site peel containing three internal chords in a cubic graph.
    n = 12
    w = (1 << 6)-1
    m = tuple((1<<i) | (1<<(i+3)) for i in (0,1,2,6,7,8))
    d = sum(bool(e & w and e & ~w) for e in cycle(n)+m)
    a = Q(2,5)
    check(d == 2 < 6*a and 6 > 12*a and (1-2*a)*6 > n-sum(m).bit_count())
    # On a bare 8-cycle, the full witness has minimum ratio 2/K for K<8.
    edges, _, _ = graph(8,())
    def ratio(k):
        return min(Q(8-edges[f]-edges[255^f],f.bit_count())
                   for f in subsets(255) if f.bit_count() <= k)
    check(ratio(2) == 1 > Q(2,3) and ratio(3) == Q(2,3))
    check(grow(0,1,8) == 0)
    # A later piece alone need not obey the bound for a prefix.
    def boundary(u,f):
        return edges[u]-edges[f]-edges[u^f]
    first, later = 0b111, 0b11000
    check(boundary(255,first) < Q(3,4)*3)
    check(boundary(255^first,later) < Q(3,4)*2 < boundary(255,later))
    print("Counterexamples verified: short cycles, insufficient K, equality in a, "
          "and a non-prefix subcollection.")


def kernels():
    """Per-site cost to erase all incident retained edges at mass x.

    Enumerate allocations on two equal halves for a constant 1/2 kernel
    and for the indicator that both ends lie in the same half. Normalize
    unordered edge costs by the number of sites, not the number of pairs.
    """
    M = 70
    profiles = []
    for kernel in (((Q(1,2),)*2,)*2, ((1,0),(0,1))):
        best = [None]*(M+1)
        for i in range(M//2+1):
            for j in range(M//2+1):
                rest = (Q(M//2-i,M),Q(M//2-j,M))
                cost = sum(kernel[h][k]*(Q(1,4)-rest[h]*rest[k])/2
                           for h in range(2) for k in range(2))
                if best[i+j] is None or cost < best[i+j]:
                    best[i+j] = cost
        profiles.append(best)
    for j,(flat,split) in enumerate(zip(*profiles)):
        x = Q(j,M)
        y = min(x,Q(1,2))
        check(flat == x/2-x*x/4)
        check(split == x/2-(y*y+(x-y)**2)/2)
    budget = Q(6,49)
    erased = [max(Q(i,M) for i,c in enumerate(p) if c <= budget) for p in profiles]
    check(erased == [Q(2,7),Q(3,7)])
    print(f"Mean retention 1/2, cost per site {budget}: erased masses "
          f"{erased[0]} (constant), {erased[1]} (two equal cliques).")


if __name__ == "__main__":
    exhaustive()
    large_girth()
    sparse_family()
    omitted_hypotheses()
    kernels()
    print("All exact checks passed.")
