"""Exact finite controls for pages 18-21. Python 3.10+, standard library.

Uniform vertex colours open an edge when its endpoints agree (p=1/q).
Refresh each record independently with probability 1/2. Compare the full
channel calculation to averaging over every unrefreshed query subset.
These small examples test identities and finite bounds, not asymptotics.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask
    yield 0


def zeta(values):
    """Sum a table over all submasks of each index."""
    out = list(values)
    for i in range(len(out).bit_length()-1):
        b = 1 << i
        for s in range(len(out)):
            if s & b:
                out[s] += out[s ^ b]
    return out


def cores(n, edges, g):
    """Check peeling, cycle-space size and the directed-segment encoding."""
    N, d = 1 << len(edges), g//2
    incident = [sum(1 << i for i,e in enumerate(edges) if v in e) for v in range(n)]
    arcs = {(a,b):1 << i for i,e in enumerate(edges) for a,b in (e,e[::-1])}
    paths = {}
    def extend(path, mask):
        if mask:
            pair = path[0], path[-1]
            check(pair not in paths, "ambiguous short path")
            paths[pair] = mask
        if len(path) <= d:
            for v in range(n):
                if v not in path and (path[-1],v) in arcs:
                    extend(path+[v],mask | arcs[path[-1],v])
    for v in range(n):
        extend([v],0)
    even = zeta([int(all((s & e).bit_count()%2 == 0 for e in incident))
                 for s in range(N)])
    rank, core = [], []
    for s in range(N):
        labels, r = list(range(n)), 0
        for i,(u,v) in enumerate(edges):
            if s >> i & 1:
                a,b = labels[u],labels[v]
                r += a == b
                labels = [a if x == b else x for x in labels]
        check(even[s] == 1 << r and (not r or s.bit_count()>g), "rank or girth")
        rank.append(r)
        h = s
        while leaf := next((h & e for e in incident if (h & e).bit_count()==1),0):
            h ^= leaf
        core.append(h)
        check(rank[h] == r and bool(h) == bool(r), "peeling changed rank")
        if h != s or not h:
            continue
        todo = {e for e,b in arcs.items() if h & b}
        nbr = [sorted(v for u,v in todo if u==i) for i in range(n)]
        recovered = segments = 0
        while todo:
            start = u,v = min(todo)
            walk = [u]
            while (u,v) in todo:
                todo.remove((u,v))
                walk.append(v)
                u,v = v,nbr[v][(nbr[v].index(u)+1)%len(nbr[v])]
            check((u,v)==start and len(walk)-1>g, "short or broken orbit")
            for i in range(0,len(walk)-1,d):
                recovered |= paths[walk[i],walk[min(i+d,len(walk)-1)]]
                segments += 1
        size = h.bit_count()
        limit = 2*size//d + 2*size//(g+1)
        check(recovered==h and segments<=limit, "segment code")
    counts = zeta([int(h==s) for s,h in enumerate(core)])
    for s,h in enumerate(core):
        t = 2*h.bit_count()
        bound = sum(len(paths)**i for i in range(1+t//d+t//(g+1)))
        check(even[s] <= counts[s] <= bound, "rank by counting codes")
    return rank, core, counts[-1]-1


def comparison(edges, mass, tv):
    """Two uniform length-four closed walks on K3,3, with replacement.

    At t=1/4 the test rejects iff both centred products are positive.
    Scale each centred label by 2 for the trace calculation.
    """
    lookup = {(a,b):1 << i for i,e in enumerate(edges) for a,b in (e,e[::-1])}
    walks = Counter()
    for w in product(range(6),repeat=4):
        ids = [lookup.get(pair) for pair in zip(w,w[1:]+w[:1])]
        if all(ids):
            walks[ids[0]^ids[1]^ids[2]^ids[3]] += 1
    T, B, total = sum(walks.values()), walks[0], sum(mass)
    tr = [sum(c*(-1)**((w & s).bit_count()) for s,c in walks.items())
          for w in range(len(mass))]
    check(T>B and min(tr)>=0 and F(3,4)**4/(2*T)<F(1,16), "test threshold")
    mean = F(sum(x*y for x,y in zip(tr,mass)),total)
    check(B < mean <= B+2*tv[4]*(T-B), "singleton trace term")
    def reject(weights):
        return F(sum(y*(T+x)**2 for x,y in zip(tr,weights)),4*T*T*sum(weights))
    diff = abs(reject(mass)-reject([1]*len(mass)))
    check(0 < diff <= tv[8], "comparison by queried TV")
    print(f"  {T} walks, {T-B} with singletons. Scaled trace {mean}, iid {B}.")
    print(f"  Two-walk rejection gap {diff} <= eight-record TV {tv[8]}.")


def audit(name,edges,g,q):
    n, m = max(max(e) for e in edges)+1, len(edges)
    N = 1 << m
    rank, core, count = cores(n,edges,g)
    raw = [0]*N
    for z in product(range(q),repeat=n):
        raw[sum(1 << i for i,(u,v) in enumerate(edges) if z[u]==z[v])] += 1
    # Apply the independent binary channels directly to the joint histogram.
    mass = raw.copy()
    for i in range(m):
        bit = 1 << i
        for w in range(N):
            if not w & bit:
                a,b = mass[w],mass[w|bit]
                mass[w],mass[w|bit] = (2*q-1)*a+(q-1)*b, a+(q+1)*b
    total = q**n*(2*q)**m
    check(sum(mass)==total,"normalization")
    # Sum the worst rank error over all unrefreshed subsets. Alternatively,
    # charge each distinct nonempty core H at probability at most 2^(-|H|).
    worst = zeta([q**r-1 for r in rank])
    bound = zeta([(q**rank[h]-1)*(N >> h.bit_count()) if h==s else 0
                  for s,h in enumerate(core)])
    tv = [F(0)]*(m+1)
    ratios, direct = {}, {}
    D = q**n*(q-1)**m
    for s in range(N):
        k = s.bit_count()
        before, after = Counter(), Counter()
        for w in range(N):
            before[w&s] += raw[w]
            after[w&s] += mass[w]
        err = 0
        for w in subsets(s):
            b = (q-1)**(k-w.bit_count())
            expected = total*b//q**k
            err += abs(after[w]-expected)
            value = before[w]*q**k*((q-1)**m//b)
            check(abs(value-D) <= D*(q**rank[s]-1), "unrefreshed ratio")
            ratios[s,w] = value
            direct[s,w] = after[w]*D*2**k, expected
            check(abs(after[w]-expected)*2**k <= expected*worst[s], "rank average")
        check((after[s]-total//q**k)*2**k == (total//q**k)*worst[s], "all-open maximum")
        check(worst[s]*(N >> k) <= bound[s], "core union bound")
        tv[k] = max(tv[k],F(err,2*total))
    # Pattern ratios use common denominator D. Refreshing a coordinate
    # averages its ratio with that of the pattern omitting this coordinate.
    for i in range(m):
        bit = 1 << i
        for s,w in ratios:
            if s & bit:
                ratios[s,w] += ratios[s^bit,w & ~bit]
    for key,(num,den) in direct.items():
        check(ratios[key]*den == num, "refresh identity")
    check(len(ratios)==3**m and max(tv[:g+1])==0, "forest tests")
    print(f"{name}, p=1/{q}, girth>{g}: {N} subsets, {len(ratios)} patterns, "
          f"{count} nonempty cores, rank {rank[-1]}.")
    print(f"  TV {tv[m]}, maximum relative error {F(worst[-1],N)}, core bound {F(bound[-1],N)}.")
    if name=="K3,3":
        comparison(edges,mass,tv)


if __name__=="__main__":
    audit("C8 with leaf",[(i,(i+1)%8) for i in range(8)]+[(0,8)],7,2)
    audit("Theta",[(u,v) for i in (1,3,5) for u,v in ((0,i),(i,i+1),(i+1,7))],5,3)
    audit("K3,3",[(i,j) for i in range(3) for j in range(3,6)],3,2)
    # With probability 1/64 replace an iid 8-bit word by the all-ones word.
    law = [63]*255+[63+256]
    tv = F(sum(abs(v-64) for v in law),2*sum(law))
    rel = F(max(abs(v-64) for v in law),64)
    check(tv < F(1,64) < 1 < rel, "TV does not control relative error")
    print(f"Rare replacement: TV {tv} < 1/64, maximum relative error {rel} > 1.")
    print("All exact checks passed.")
