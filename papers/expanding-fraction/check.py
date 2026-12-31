"""Exact finite checks for The expanding fraction. Run with Python 3.10+.
All comparisons use integers or fractions. No packages are required.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, gcd

def graph(n, edges):
    nb = [0]*n
    for u,v in edges:
        assert 0<=u<n and 0<=v<n and u!=v and nb[u]>>v&1==0
        nb[u] |= 1<<v
        nb[v] |= 1<<u
    return tuple(nb)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1)&s

def cut(G, S, W):
    return sum((G[v] & W & ~S).bit_count() for v in bits(S))

def example(mixed):
    # K_3,3 presented as a hexagon with its three opposite chords.
    E = [(i,i+3) for i in range(3)]
    nxt = 6
    cycle = []
    for i in range(6):
        l = 1 if mixed else 6*int(i==0)
        path = [i]+list(range(nxt,nxt+l))+[(i+1)%6]
        cycle.extend(path[:-1]); E += list(zip(path,path[1:]))
        nxt += l
    return graph(12,E), cycle

def small(G, cycle, mixed):
    n = len(G)
    V = (1<<n)-1
    assert sorted(cycle)==list(range(n))
    assert all(G[x]>>cycle[(i+1)%n]&1 for i,x in enumerate(cycle))
    assert [a.bit_count() for a in G]==[3]*6+[2]*6
    for K in (1,2,3):
        # Even disconnected blocks are allowed in the following direct checks.
        blocks = {S:cut(G,S,V) for S in subsets(V) if S.bit_count()<=K}
        # Integral partition minimum by exact recursion on the first remaining site.
        @lru_cache(None)
        def opt(U):
            if not U: return 0
            b = U&-U
            return min(c+opt(U^S) for S,c in blocks.items() if S&b and S&U==S)
        answer = Q(opt(V),2*n)
        assert answer==Q(1,4)+Q(1,K)
        # Feasible exact partition and a nonnegative dual for all three problems.
        partition = [sum(1<<v for v in cycle[i:i+K]) for i in range(0,n,K)]
        assert Q(sum(blocks[t] for t in partition),2*n)==answer
        y = [nb.bit_count()-2+Q(2,K) for nb in G]
        assert min(y)>=0 and sum(y)/(2*n)==answer
        assert all(sum(y[i] for i in bits(S))<=c for S,c in blocks.items())
        print(f"  K={K}  cover=partition=integral={answer}")
    # Exhaustive witness search at a=1, K=3.
    cand = [0]
    for W in subsets(V):
        if all(cut(G,S,W)>=S.bit_count() for S in blocks if S&W==S):
            cand.append(W)
    w = max(cand,key=int.bit_count)
    frac = Q(w.bit_count(),n)
    assert frac==(Q(1) if mixed else Q(2,3))
    # Optimal capped weight, with a matching certificate for the upper bound.
    x = [Q(1)]*6+[Q(1) if mixed else Q(2,3)]*6
    assert min(x)>=0 and max(x)<=1
    assert all(sum(x[i] for i in bits(S))<=c for S,c in blocks.items())
    ub = n if mixed else 6+sum(blocks[7<<i] for i in (6,9))
    assert sum(x)==ub
    print(f"  s(1,3)={frac}  capped mean={sum(x)/n}")

def connected_sets(G,K):
    stage = {1<<i for i in range(len(G))}
    for _ in range(K):
        new = set()
        for S in stage:
            yield S
            front = 0
            for i in bits(S):
                front |= G[i]
            if S.bit_count()<K:
                for v in bits(front & ~S):
                    new.add(S|(1<<v))
        stage = new

def finite_lift(D, offsets, Kmax, h, w):
    # A finite bipartite base with a Hamiltonian cycle, then a cyclic lift.
    # This tests the subdivision argument independently of the group construction.
    L = 1
    for k in range(1,Kmax+1):
        L = L*k//gcd(L,k)
    r = offsets[0]
    diffs = offsets[1:]
    assert len(diffs)==D and diffs[:2]==[0,1]
    m = 2*r*(L//gcd(2*r,L))
    assert w<=h and h%L==w%L==0
    E = []
    for i in range(m//2):
        layer,k = divmod(i,r)
        for d in diffs[2:]:
            E.append((2*i+1, 2*(layer*r+(k+d)%r)))
    C = []
    nxt = m
    long_sites = 0
    for i in range(m):
        length = w//m + (i<w%m)
        if i==0:
            length += h-w
            long_sites = ((1<<length)-1)<<nxt
        path = [i]+list(range(nxt,nxt+length))+[(i+1)%m]
        nxt += length
        E.extend(zip(path,path[1:]))
        C.extend(path[:-1])
    n = m+h
    assert sorted(C)==list(range(n))
    G = graph(n,E)
    assert all(G[x]>>C[(i+1)%n]&1 for i,x in enumerate(C))
    assert [a.bit_count() for a in G]==[D]*m+[2]*h
    V = (1<<n)-1
    W = V ^ long_sites
    B = max(1,(w+m-1)//m)
    a = min(Q(D-2,1+2*B),Q(2,B))
    count=0
    for S in connected_sets(G,Kmax):
        t = S.bit_count()
        # The forest equality on connected pieces implies all K dual constraints.
        assert cut(G,S,V)==(D-2)*(S&((1<<m)-1)).bit_count()+2
        if not (S&long_sites):
            assert cut(G,S,W)>=a*t
        count+=1
    for K in range(1,Kmax+1):
        assert n%K==0
        cells = [sum(1<<v for v in C[i:i+K]) for i in range(0,n,K)]
        assert Q(sum(cut(G,S,V) for S in cells),2*n)==Q((D-2)*m,2*n)+Q(1,K)
    return count


def matched_example(D, r, alpha, t):
    """The rounding on pp. 5-6 at j=3, including cutoffs beyond the girth guarantee."""
    L = 6
    length = L**2
    m = r*length
    lam = Q(D-2, 2)
    c = alpha*lam
    h = L*ceil(((lam-c)*m+r)/(c*L))
    w = L*floor((t-alpha)*m/(alpha*L))
    n = m+h
    assert 0 <= w <= h and c*n >= lam*m+r
    # r disjoint even cycles, with D-2 additional matchings between odd and
    # even vertices of successive cycles. The base is connected and bipartite.
    E = []
    cycles = []
    nxt = m
    for s in range(r):
        old = s*length
        other = ((s+1) % r)*length
        for k in range(length//2):
            for d in range(2, D):
                E.append((old+2*k+1, other+2*((k+d) % (length//2))))
        C = []
        for v in range(old, old+length):
            count = w//m + (v < w % m) + (h-w if v == 0 else 0)
            C.append(v)
            C.extend(range(nxt, nxt+count))
            nxt += count
        E.extend(zip(C, C[1:] + C[:1]))
        cycles.append(C)
    assert nxt == n and all(len(C) % L == 0 for C in cycles)
    assert sorted(v for C in cycles for v in C) == list(range(n))
    G = graph(n, E)
    assert [a.bit_count() for a in G] == [D]*m+[2]*h
    assert all(not G[u] & G[v] for u, v in E)
    assert len(E) == n + lam*m
    # Count the actual cut for every K. For K>n a single part has cost zero.
    for K in range(1, n+1):
        block = [-1]*n
        parts = 0
        for C in cycles:
            for i, v in enumerate(C):
                if i % K == 0:
                    parts += 1
                block[v] = parts
        cut_edges = sum(block[u] != block[v] for u, v in E)
        assert parts <= Q(n, K)+r
        assert cut_edges <= lam*m + parts
        assert Q(cut_edges, n) <= c+Q(1, K)
        if K <= 3:
            assert Q(cut_edges, n) == lam*m/n+Q(1, K)
    return n

def check_rounding():
    cases = cutoffs = 0
    for D in (3, 4, 5):
        for r in (1, 2, 3):
            for alpha in (Q(1, 3), Q(1, 2), Q(4, 7), Q(1)):
                orders = set()
                for t in sorted({alpha, (1+alpha)/2, Q(1)}):
                    n = matched_example(D, r, alpha, t)
                    orders.add(n)
                    cutoffs += n
                    cases += 1
                assert len(orders) == 1
    print(f"Checked the all-cutoff bound on {cases} further graphs at {cutoffs} cutoffs.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled.")
    for mixed in (False,True):
        print("Distributed" if mixed else "Concentrated")
        small(*example(mixed),mixed)
    graphs = sets = 0
    # K_{3,3}, K_{4,4}, K_{5,5}, and the 14-site Heawood graph.
    for D,offsets,K in [(3,[3,0,1,2],3),(4,[4,0,1,2,3],3),
                        (5,[5,0,1,2,3,4],3),(3,[7,0,1,3],5)]:
        L=6 if K==3 else 60
        for h in (0,2*L,6*L):
            for w in range(0,h+1,L):
                sets+=finite_lift(D,offsets,K,h,w)
                graphs+=1
    print(f"Checked {graphs} additional instances and {sets} connected sets.")
    check_rounding()
    print("Finite checks do not verify limits, novelty or the cited operational results.")
