"""Finite checks for When do short cycles predict the next frame?
Use Python 3.10+ without -O. No third-party packages, network or random draws.
Ranks, multiplicities and moment comparisons use integers. Entropies use floats.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import log, log2

def indices(a):
    while a:
        i = a & -a
        yield i.bit_length() - 1
        a ^= i

def submasks(a):
    b = a
    while True:
        yield b
        if not b:
            break
        b = (b-1) & a

def parity(a):
    return a.bit_count() & 1

def rank(items):
    pivots = {}
    for u in items:
        while u:
            i = u.bit_length()
            if i not in pivots:
                pivots[i] = u
                break
            u ^= pivots[i]
    return len(pivots)

def bits(n):
    return range(1 << n)

def sign(u):
    return (-1)**parity(u)

def entropy(counts):
    t = sum(counts)
    return sum(-x/t * log2(x/t) for x in counts if x)

def h(p):
    return entropy((p, 1-p))

def psi(t):
    return 1-h((1+t)/2)

def incidence(n, edges):
    return [sum(1 << i for i, e in enumerate(edges) if v in e)
            for v in range(n)]

def cutwords(n, edges):
    return [sum(parity(s & ((1 << u) | (1 << v))) << i
                for i, (u,v) in enumerate(edges)) for s in bits(n)]

def cycles(rows):
    full = 0
    for v in rows:
        full |= v
    return [z for z in submasks(full) if all(not parity(v & z) for v in rows)]

def labels(m, checks):
    return [sum(parity(x & c) << i for i,c in enumerate(checks)) for x in bits(m)]

def channel(n, edges):
    # At p=1/10 every output probability has denominator 2^n * 10^m.
    m = len(edges)
    return [sum(9**(m-(z^w).bit_count()) for w in cutwords(n,edges))
            for z in bits(m)]

def count_mixture(c, fibre):
    return [sum(c[y^a] for a in fibre) for y in range(len(c))]

def risk(c, labels_by_shift):
    centre = count_mixture(c, [a for a,s in enumerate(labels_by_shift) if not s])
    return entropy(centre) - entropy(c)

def verify_movie(n, E):
    # Three frames. Directly sum the probability of each full trajectory
    # at twist 0, then compute every signed moment by a Walsh transform.
    m = len(E)
    c = channel(n,E)
    N = 1 << m
    moments = [c[(a >> (2*m)) ^ ((a >> m) & (N-1))] *
               c[((a >> m) & (N-1)) ^ (a & (N-1))] for a in bits(3*m)]
    for i in range(3*m):
        s = 1 << i
        for j in range(len(moments)):
            if not j & s:
                v,w = moments[j],moments[j+s]
                moments[j],moments[j+s] = v+w,v-w
    Z = cycles(incidence(n,E))
    for a,b,w in product(bits(m), repeat=3):
        v = moments[(a << (2*m)) | (b << m) | w]
        if a^b^w or a not in Z or w not in Z:
            assert v == 0
        else:
            t = a.bit_count()+w.bit_count()
            assert v*5**t == moments[0]*4**t
    # In a three-frame movie a twist translates the middle frame only.
    for k in range(m+1):
        ids = labels(m,[z for z in Z if z.bit_count()<=k])
        bs = {((i >> m) & (N-1)) for i,t in enumerate(moments) if t and
              max((i >> (2*m)).bit_count(),((i >> m)&(N-1)).bit_count(),
                  (i & (N-1)).bit_count())<=k}
        for a in bits(m):
            assert (ids[a]==0) == all(not parity(b&a) for b in bs)
    return len(moments)

def finite_tests():
    ng = nw = kl = 0
    for n in range(2,5):
        pairs = list(combinations(range(n),2))
        for g in range(1,1<<len(pairs)):
            E = [pairs[i] for i in indices(g)]
            m = len(E)
            c = channel(n,E)
            Z = cycles(incidence(n,E))
            assert sum(c) == (1 << n)*10**m
            ng += 1
            prev = m
            for k in range(m+1):
                ids = labels(m, [z for z in Z if z.bit_count()<=k])
                avg = {t:count_mixture(c,[a for a,u in enumerate(ids) if u==t])
                       for t in set(ids)}
                R = risk(c,ids)
                assert -1e-10 <= R <= prev+1e-10
                prev = R
                for a,t in enumerate(ids):
                    shifted = [c[y^a] for y in bits(m)]
                    b = avg[t]
                    ratio = sum(b)//sum(shifted)
                    div = sum(x*log2(x*ratio/y) for x,y in zip(shifted,b))/sum(shifted)
                    assert abs(div-R) < 1e-10
                    kl += 1
                assert (R<1e-10) == (len(set(ids))==len(Z))
                nw += 1
    print('Nonempty edge sets on 2 to 4 labelled vertices:',ng)
    print('Exact-identification and monotonicity checks:',nw)
    print('Individual KL checks against the conditional mixture:',kl)

def derivative_bound(k,t,b):
    s = F(1)
    for _ in range(k//2):
        s = 1-(1-t*s)**b
    return s*s

def erasures():
    cases = gains = tests = 0
    for n in range(2,6):
        E0 = list(combinations(range(n),2))
        for g in range(1,1<<len(E0)):
            E = [E0[i] for i in indices(g)]
            m = len(E)
            rows = incidence(n,E)
            Z = cycles(rows)
            b = max(2, max(x.bit_count() for x in rows)-1)
            sub = [[z for z in Z if not z & ~a] for a in bits(m)]
            # Short even supports <= k generate the same space as short cycles.
            for k in range(n+1):
                L = [z for z in Z if z.bit_count()<=k]
                r = rank(L)
                rA = [rank(L + h)-r for h in sub]
                for a in bits(m):
                    # An independent calculation by eliminating unobserved edges.
                    alt = a.bit_count()-rank(x&a for x in rows)-r+rank(z&~a for z in L)
                    assert rA[a]==alt
                    cases += 1
                increments = [0]*m
                for a in bits(m):
                    for i in indices(a):
                        d = rA[a]-rA[a^(1<<i)]
                        assert d in (0,1)
                        if d:
                            assert not any(z.bit_count()<=k and (z>>i)&1 for z in sub[a])
                        increments[a.bit_count()-1] += d
                        gains += 1
                for t in (F(1,b),F(16,25),F(1)):
                    deriv = sum(F(j,m)*t**i*(1-t)**(m-1-i)
                                for i,j in enumerate(increments) if j)
                    assert deriv <= derivative_bound(k,t,b)
                    tests += 1
                if n<=4:
                    t = F(16,25)
                    val = sum(j*t**a.bit_count()*(1-t)**(m-a.bit_count())
                              for a,j in enumerate(rA) if j)
                    assert risk(channel(n,E),labels(m,L)) <= val + 1e-10
    print('Erasure ranks checked two ways:',cases)
    print('Individual one-edge increments:',gains)
    print('Percolation derivative comparisons:',tests)

def illustration():
    E = [(0,1),(1,2),(2,3),(3,0),(1,4),(2,4)]
    c = channel(5,E)
    Z = cycles(incidence(5,E))
    print('House graph at p=0.1. Sensors, visible dimension, residual bits per lamp')
    for k in [1,2,3,4,5,6]:
        L = [z for z in Z if z.bit_count()<=k]
        print(k,rank(L),f'{risk(c,labels(len(E),L))/len(E):.10f}')
    # Two distinct length-three checks determine the length-four outer cycle.
    diamond = [(0,1),(1,2),(2,3),(3,0),(0,2)]
    Z = cycles(incidence(4,diamond))
    assert rank(z for z in Z if z.bit_count()<=3)==rank(Z)==2
    count = sum(verify_movie(n,E) for n,E in [
        (4,[(0,1),(1,2),(2,3)]),(3,[(0,1),(1,2),(2,0)]),
        (4,diamond),(5,E)])
    print('Three-frame moments from trajectory probabilities:',count)

def tree_checks():
    # Two depth-one stars, with independent reveal on each of four leaves.
    # Enumerate spin configurations, revealed labels, edge orders and noises.
    # Compare the direct conditional mean for the middle sign to the product
    # of two independent broadcast estimates. All weights are integers.
    p, t, a = F(1,10), F(2,3), F(1,2)
    lam = 1-2*p
    def posterior(xs):
        pos = neg = 1
        for sign_bit in xs:
            if sign_bit == 1:
                pos *= 9
            else:
                neg *= 9
        return F(pos-neg,pos+neg)
    bins = {}
    for roots, leaves, errors in product(bits(2),bits(4),bits(4)):
        endpoints = 3*(roots&1)+12*(roots>>1)
        displayed = endpoints^leaves^errors
        base = 9**(4-errors.bit_count())
        for earlier, pinned in product(bits(4),repeat=2):
            key = earlier, displayed & earlier, pinned, leaves & pinned
            weights = bins.setdefault(key,[0,0])
            weights[parity(roots)] += base*(2**earlier.bit_count())
    assert sum(sum(x) for x in bins.values()) == 64*10**4*3**4*2**4
    for (earlier,displayed,pinned,leaves),(yes,no) in bins.items():
        seen = earlier&pinned
        a1 = posterior(sign((displayed^leaves)&(1<<j)) for j in indices(seen&3))
        a2 = posterior(sign((displayed^leaves)&(1<<j)) for j in indices(seen&12))
        assert F(yes-no,yes+no) == a1*a2
    print('Exact two-tree posterior identities:',len(bins))
    # Independently enumerate linear estimator second moments on binary trees.
    for depth in (1,2,3,4):
        paths = []
        for j in range(2**depth):
            paths.append({(r,j>>r) for r in range(depth)})
        second = F()
        for i,P in enumerate(paths):
            for j,Q in enumerate(paths):
                second += a**(1+(i!=j))*t**len(P|Q)*lam**len(P^Q)
        mean = a*(2*t*lam)**depth
        z = 2*t*lam**2
        assert second/mean**2 == 1/(a*z**depth)+sum(z**(-j) for j in range(depth))/2
    print('Linear estimator moment identities at depths 1 through 4: OK')
    x = float(lam**2)
    # Antiderivatives of the two analytic bounds for degree three.
    def low(y):
        return 2/log(2)*(y-log(y)-1/(4*y))
    def high(y):
        return -4/y+2/(y*y)-1/(3*y**3)
    print('d=3, p=0.1. Asymptotic lower and upper bounds:',
          f'{low(x)-low(.5):.10f}', f'{high(x)-high(.5):.10f}')
    assert 0<low(x)-low(.5)<high(x)-high(.5)<1


def span(basis):
    seq=[0]
    for x in basis:
        seq += [v^x for v in seq]
    return seq

def cycle_basis(n,edges):
    # Kernel basis by independent column elimination, with edge witnesses.
    pivots,out={},[]
    for i,(u,v) in enumerate(edges):
        w,c=(1<<u)^(1<<v),1<<i
        while w:
            j=w.bit_length()
            if j not in pivots:
                pivots[j]=w,c
                break
            a,b=pivots[j]
            w,c=w^a,c^b
        if not w:
            out.append(c)
    assert len(out)+rank(incidence(n,edges))==len(edges)
    return out

def syndrome_entropy(basis, bias):
    # Integer Walsh inversion for the distribution of B times the noise.
    # Character at i is the product of biases on the corresponding cycle.
    den=1
    for z in bias:
        den*=z.denominator
    vals=[]
    for w in span(basis):
        v=den
        for i in indices(w):
            z=bias[i]
            v=(v//z.denominator)*z.numerator
        vals.append(v)
    for i in range(len(basis)):
        s=1<<i
        for j in range(len(vals)):
            if not j&s:
                a,b=vals[j],vals[j+s]
                vals[j],vals[j+s]=a+b,a-b
    assert min(vals)>=0 and sum(vals)==den*len(vals)
    return entropy(vals)

def marked_graphs():
    base=list(combinations(range(4),2))
    basis=cycle_basis(4,base)
    shape=[(0,1),(1,2),(2,3),(3,0),(3,4),(4,5),(5,6),(6,7)]
    lam=F(4,5)
    x=lam**4
    profiles=[]
    for name,pair,P in [('path',(4,6),0b01100000),('parallel',(0,2),0b00000011)]:
        observed=[[0,0],[0,0]]
        for w in bits(8):
            observed[parity(w&15)][parity(w&P)] += 9**(8-w.bit_count())
        gamma=sum(F((u-v)**2,u+v) for u,v in observed)/10**8
        assert gamma==(x if name=='path' else 2*x/(1+x))
        E=[]
        n=4
        for i,j in base:
            vertices={pair[0]:i,pair[1]:j}
            for h in range(8):
                if h not in vertices:
                    vertices[h]=n
                    n+=1
            E.extend((vertices[u],vertices[v]) for u,v in shape)
        B=cycle_basis(n,E)
        Z=span(B)
        deg=sorted(z.bit_count() for z in incidence(n,E))
        hist=[rank(w for w in Z if w.bit_count()<=k) for k in range(len(E)+1)]
        assert hist==[0 if k<4 else len(base)+rank(w for w in span(basis)
                   if 2*w.bit_count()<=k) for k in range(len(E)+1)]
        assert len(Z)==len(set(Z))==512
        profiles.append((n,deg,hist,{w for w in Z if w.bit_count()<6}))
        # Every internal square parity is given, no traversing one is given.
        L=[15<<(8*j) for j in range(len(base))]
        direct=(len(B)-len(L)-syndrome_entropy(B,[lam]*len(E))
                +syndrome_entropy(L,[lam]*len(E)))
        reduced=0
        for flags in product(observed,repeat=len(base)):
            chance=F(1)
            bias=[]
            for (u,v) in flags:
                chance*=F(u+v,10**8)
                bias.append(F(abs(u-v),u+v))
            reduced += float(chance)*(len(basis)-syndrome_entropy(basis,bias))
        assert abs(direct-reduced)<1e-10
        assert abs(direct-risk_on_unions(B,L,len(E),lam))<1e-10
        print('K4 replacements at p=0.1 and k=4:',name,'gamma =',gamma,
              'risk per lamp =',f'{direct/len(E):.10f}')
    assert profiles[0]==profiles[1]
    print('Same size, vertex degrees, all 49 dimensions and even masks below width 6: OK')
    y=float(2*x/(1+x))
    low=lambda v: 2/log(2)*(v-log(v)-1/(4*v))
    print('Asymptotic lower bound for parallel replacement:',f'{(low(y)-low(.5))/8:.10f}')

def risk_on_unions(B,L,m,lam):
    # Independent convolution on the full parity label, with arbitrary
    # row ordering. The first coordinates are chosen to be the squares.
    checks=L[:]
    for v in B:
        if rank(checks+[v])>len(checks):
            checks.append(v)
    assert len(checks)==len(B)
    counts=[1]+[0]*((1<<len(B))-1)
    for j in range(m):
        u=sum(((v>>j)&1)<<i for i,v in enumerate(checks))
        counts=[9*counts[a]+counts[a^u] for a in range(len(counts))]
    assert lam==F(4,5) and sum(counts)==10**m
    mask=(1<<len(L))-1
    z=[sum(counts[v::mask+1]) for v in range(mask+1)]
    return len(B)-len(L)+entropy(z)-entropy(counts)

def exact_matrix_rank(rows):
    # Fraction-free elimination with a common factor removed after each step.
    from math import gcd
    pivots = {}
    for row in rows:
        while any(row):
            i = next(j for j, v in enumerate(row) if v)
            if i not in pivots:
                pivots[i] = row
                break
            v = pivots[i]
            w = [v[i]*a-row[i]*b for a,b in zip(row,v)]
            g = gcd(*w) or 1
            row = [a//g for a in w]
    return len(pivots)

def two_frame_ranks():
    count = 0
    for n in range(2,5):
        pairs = list(combinations(range(n),2))
        for g in range(1,1<<len(pairs)):
            E = [pairs[i] for i in indices(g)]
            m = len(E)
            c = channel(n,E)
            Z = cycles(incidence(n,E))
            for F0 in bits(m):
                axes = list(submasks(F0))
                restricted = {a:0 for a in axes}
                for j, mass in enumerate(c):
                    restricted[j&F0] += mass
                rows = [[restricted[i^j] for j in axes] for i in axes]
                assert exact_matrix_rank(rows) == sum(not z&~F0 for z in Z)
                count += 1
    print('Two-frame ranks by direct integer elimination:',count)

def group_incidence():
    # Test the dimension identity after all deletions on K5. Infer the
    # groups from minimal supports and compute incidence ranks separately.
    pairs = list(combinations(range(5),2))
    count = 0
    for g in range(1<<len(pairs)):
        edges = [pairs[i] for i in indices(g)]
        m = len(edges)
        Z = cycles(incidence(5,edges))
        simple = [w for w in Z if w and not any(v and v!=w and not v&~w for v in Z)]
        for k in range(6):
            groups = [1<<i for i in range(m)]
            L = [w for w in simple if w.bit_count()<=k]
            for w in L:
                merged = sum(a for a in groups if a&w)
                groups = [a for a in groups if not a&w]+[merged]
            J = []
            inside = 0
            for i, mask in enumerate(groups):
                vertices = {v for j in indices(mask) for v in edges[j]}
                J.extend((5+i,v) for v in vertices)
                inside += rank(z for z in Z if not z&~mask)
            gap = len(cycle_basis(5+len(groups),J))
            assert gap == rank(Z)-inside <= rank(Z)-rank(L)
            count += 1
    print('Incidence graph identities after deletion on K5:',count)

def chain_graph(lengths):
    base = list(combinations(range(4),2))
    edges = []
    n = 4+len(base)
    for i,(u,v) in enumerate(base):
        edges.extend([(u,v),(u,4+i),(v,4+i)])
    for i,length in enumerate(lengths):
        v = 4+i
        for _ in range(length):
            edges.extend([(v,n),(n,n+1),(n+1,v)])
            v = n
            n += 2
    deg = [a.bit_count() for a in incidence(n,edges)]
    line_deg = sorted(deg[u]+deg[v]-2 for u,v in edges)
    assert all(len({v for e in edges[i:i+3] for v in e})==3
               for i in range(0,len(edges),3))
    return (n,len(edges),sorted(deg),line_deg), cycle_basis(n,edges)

def triangle_chains():
    a, B = chain_graph([3]*6)
    count = 0
    for rounds in range(13):
        # Move one triangle at a time from the long chain to the other five.
        lengths = [1]*5+[13-rounds]
        for j in range(rounds):
            lengths[j%5] += 1
        b, C = chain_graph(lengths)
        assert a==b and a[1]==72
        assert rank(B)==rank(C)==rank(B+C)==27
        count += 1
    print('72-lamp triangle chains with equal full cycle spaces and both degree sequences:',count)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    finite_tests()
    illustration()
    erasures()
    tree_checks()
    marked_graphs()
    two_frame_ranks()
    group_incidence()
    triangle_chains()
    print('All checks passed.')
