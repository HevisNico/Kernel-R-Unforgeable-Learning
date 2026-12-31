"""Regular kernels hidden by forest marginals. No dependencies outside Python."""
from collections import Counter, defaultdict
from itertools import product, combinations
from fractions import Fraction as F
from random import Random
from math import prod, sqrt


def check(ok, what):
    if not ok:
        raise AssertionError(what)


def exceptional(arcs, k):
    """IDs in cycles of length <= k, including loops and parallel edges."""
    adj = defaultdict(list)
    for i, (x, y) in enumerate(arcs):
        adj[x].append((y, i))
        adj[y].append((x, i))
    out = set()
    for i, (x, y) in enumerate(arcs):
        seen = {x}
        level = [x]
        for _ in range(k - 1):
            nxt = []
            for v in level:
                for u, j in adj[v]:
                    if j != i and u not in seen:
                        nxt.append(u)
                        seen.add(u)
            level = nxt
        if y in seen:
            out.add(i)
    return out


def joint(arcs, table, skip):
    """All probabilities from uniform types, given integral weights out of 4."""
    q = len(table)
    labels = sorted({x for e in arcs for x in e})
    counts = Counter()
    for vals in product(range(q), repeat=len(labels)):
        t = dict(zip(labels, vals))
        numer = [2 if j in skip else table[t[x]][t[y]]
                 for j, (x, y) in enumerate(arcs)]
        for word in product((0, 1), repeat=len(arcs)):
            counts[word] += prod(b if s else 4-b for s, b in zip(word, numer))
    total = sum(counts.values())
    check(total == 4**len(arcs) * q**len(labels), "normalization")
    return {w:F(c, total) for w,c in counts.items()}


def verify():
    # A triangle, parallel edges, a loop and a four-cycle. All triangles,
    # parallel pairs and loops must go, even if a shorter cycle was found first.
    example = [(0,1),(1,2),(2,0),(2,3),(3,2),(3,3),(3,4),(4,5),(5,6),(6,3)]
    check(exceptional(example,3)==set(range(6)), "exception list")
    check(exceptional(example,4)==set(range(10)), "four-cycle")
    arcs = [(0,1),(1,2),(2,3),(3,0),(0,0),(1,4),(4,1)]
    skip = exceptional(arcs,3)
    check(skip=={4,5,6}, "cycles")
    for name, grid in [('constant',((2,2),(2,2))),('same half',((4,0),(0,4))),
                       ('soft',((3,1),(1,3))),
                       ('three types',((3,1,2),(1,2,3),(2,3,1)))]:
        distribution = joint(arcs,grid,skip)
        cases = 0
        for r in range(1,4):
            for ids in combinations(range(len(arcs)),r):
                sub = Counter()
                for w,p in distribution.items():
                    sub[tuple(w[i] for i in ids)] += p
                check(len(sub)==2**r and set(sub.values())=={F(1,2**r)}, "marginal")
                cases += len(sub)
        full = sum(p for w,p in distribution.items() if all(w[:4]))
        check((full==F(1,16))==(name=='constant'), "cycle witness")
        print(name, "marginal cells", cases, "P(all four open)", str(full))
    irregular = joint([(0,1),(1,2)],((4,2),(2,0)),set())
    check(irregular[(1,1)]==F(5,16), "nonregular star")
    loop = joint([(0,0)],((4,0),(0,4)),set())
    check(loop[(1,)]==1, "unrepaired loop")
    print("Nonregular star P(both) = 5/16. Unrepaired same-half loop P(open) = 1.")


def seeded():
    # A single fixed matching, with a coupled pair of experiments using the
    # same block signs. The displayed sets witness lower bounds, not maxima.
    n,L,k = 2**17,16,3
    rng = Random(52319)
    v = list(range(n))
    while True:
        rng.shuffle(v)
        edges = list(zip(v[::2],v[1::2]))
        if all(abs(a-b) not in (1,n-1) for a,b in edges):
            break
    arcs = [(i//L,j//L) for i,j in edges]
    skip = exceptional(arcs,k)
    bits = [rng.randrange(2) for _ in range(n//L)]
    base = [rng.randrange(2) for _ in edges]
    grouped = [base[j] if j in skip else int(bits[a]==bits[b])
               for j,(a,b) in enumerate(arcs)]
    print("Seeded illustration: sites",n,"block length",L,"k",k,"exceptional",len(skip))
    for label, marks in [('independent',base),('same half',grouped)]:
        ctr = Counter()
        for (u,v),m in zip(arcs,marks):
            if m:
                a,b=bits[u],bits[v]
                ctr[a,b]+=1
                ctr[b,a]+=1
        counts = [ctr[key] for key in product(range(2),repeat=2)]
        check(sum(counts)==2*sum(marks), "directed counts")
        if label=='same half':
            check(ctr[0,1]<=len(skip), "cross edge outside exception set")
        print(label,"active",sum(marks),"directed counts by planted block sign",counts)


def response():
    for q in (2,3,5,9):
        for r in range(101):
            retained=F(r,100)
            k=int(q*retained)
            y=(k+sqrt(float(q*retained-k)))/q
            reconstructed=k/q**2+(y-k/q)**2
            check(abs(reconstructed-float(retained)/q)<1.e-14,"profile")
            check(float(retained)-1.e-14<=y<=sqrt(float(retained))+1.e-14,"range")
    print("Equal-class profiles: 404 inverse and envelope checks.")


if __name__=="__main__":
    verify()
    seeded()
    response()
