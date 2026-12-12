"""Fresh finite checks for Kernel R, Parity Repair. Python 3.12, standard library."""
from itertools import product, combinations_with_replacement, combinations
from math import comb, exp
from random import Random


def perm(*cycles):
    p = list(range(5))
    for cycle in cycles:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            p[i-1] = j-1
    return tuple(p)


def mul(a, b):
    return tuple(a[i] for i in b)


def fold(seq):
    a = e
    for b in seq:
        a = mul(a, b)
    return a


def power(a, k):
    return fold([a]*k)


e, h, g = perm(), perm((1,2,3)), perm((1,2,3,4,5))
h2 = mul(h,h)
C3 = (e,h,h2)
A, B0, C0, d = g, perm((1,2,3,5,4)), perm((1,2,4,5,3)), perm((1,4),(3,5))
As = [A]*4 + [B0]*4 + [C0]
Ds = [d]*9


def generated(*gens):
    found, active = {e}, [e]
    while active:
        a = active.pop()
        for b in gens:
            v = mul(a,b)
            if v not in found:
                found.add(v)
                active.append(v)
    return len(found)


def group_checks():
    assert generated(h,g) == generated(h2,g) == 60
    assert power(h,3) == power(d,2) == e
    K = {mul(power(A,i),power(B0,j)) for i,j in product(range(5), repeat=2)}
    KC = {mul(a,C0) for a in K}
    assert len(K) == len(KC) == 25 and d not in K|KC and e not in KC
    replacements = set()
    for u, pat, distinct in [(h,As,6),(h,Ds,3),(h2,Ds,3)]:
        raw = [fold([power(u,(-j)%3), t, power(u,(j+1)%3)])
               for j,t in enumerate(pat)]
        assert len(set(raw)) == distinct
        for a in set(raw):
            assert a != e and power(a,5) == e and generated(h,a) == 60
        if pat == Ds:
            replacements.update(raw)
        for bits in product(range(2),repeat=9):
            y = fold(a if bit else u for a,bit in zip(raw,bits))
            assert y == fold(t for t,bit in zip(pat,bits) if bit)
            if pat == As:
                assert (y in (e,d)) == (sum(bits)==0)
            else:
                assert y == (d if sum(bits)%2 else e)
    palette = {fold([C3[b],d,C3[-b],u]) for b in range(3) for u in (h,h2)}
    assert replacements == palette and len(palette) <= 6
    count = 0
    for row in product(C3, repeat=9):
        assert fold(row) == fold(mul(a,h) for a in row)
        count += 1
    print("Pattern selections", 3*512, "baseline pairs", count, "D palette", len(palette))


def interpolation():
    ok = boundary = 0
    for M in range(1,81):
        for r in range(M):
            for degree in range(M-r+1):
                # A degree-j monomial is one on C(M-j,s-j) words of weight s.
                rhs = sum(comb(s-1,r)*comb(M-degree,s-degree)
                          for s in range(max(degree,r+1),M+1)) % 2
                if degree < M-r:
                    assert rhs == int(degree == 0)
                    ok += 1
                else:
                    assert rhs != int(degree == 0)
                    boundary += 1
    print("Interpolation cases", ok, "strict-boundary failures as expected", boundary)


def reduce_bits(basis, x):
    while x:
        k = x.bit_length()-1
        if k not in basis:
            break
        x ^= basis[k]
    return x


def basis(seq):
    b = {}
    for value in seq:
        a = reduce_bits(b, value)
        if a:
            b[a.bit_length()-1] = a
    return b


def quadratics(V):
    return basis(a & b for a,b in combinations_with_replacement(V,2))


def lin(V,rng):
    a = 0
    for v in V:
        if rng.getrandbits(1):
            a ^= v
    return a


def parity(x):
    return x.bit_count() & 1


def certificate(Q,f):
    # Rows of Q have required parity zero. Row f has required parity one.
    a = reduce_bits(Q,f)
    if a == 0:
        return None
    pivot = a.bit_length()-1
    mask = 1 << pivot
    for i in sorted(Q):
        if parity(Q[i] & mask):
            mask |= 1 << i
    assert all(not parity(v & mask) for v in Q.values()) and parity(f & mask)
    assert mask.bit_count() <= len(Q)+1
    return mask


def gate_tests():
    rng = Random(12821)
    outcomes = [0,0,0]
    for trial in range(3000):
        V = [(1<<64)-1] + [rng.getrandbits(64) for _ in range(4+trial%4)]
        u,v,w = (lin(V,rng) for _ in range(3))
        new = u & v
        oldQ = quadratics(V)
        newQ = quadratics(V+[new])
        rhs = basis(list(oldQ.values())+[a & new for a in V])
        assert len(rhs)==len(newQ)
        assert not any(reduce_bits(newQ,x) for x in rhs.values())
        f = [lin(oldQ.values(),rng), lin(oldQ.values(),rng) ^ (new & w),
             rng.getrandbits(64)][trial%3]
        old, fresh = certificate(oldQ,f), certificate(newQ,f)
        assert (fresh is None) == (reduce_bits(rhs,f)==0)
        if old is None:
            assert fresh is None
            outcomes[0] += 1
        elif fresh is None:
            outcomes[1] += 1
        else:
            change = fresh ^ old
            assert not parity(f & change) and not any(parity(x & change) for x in oldQ.values())
            outcomes[2] += 1
    assert all(outcomes)
    print("One-gate tests", sum(outcomes), "already solved, killed, survived", outcomes)


def prefix_tests():
    rng = Random(12822)
    checks = 0
    for trial in range(180):
        # Nine public Boolean inputs, on the full cube or a random subset.
        ones = (1<<512)-1 if trial%3 == 0 else rng.getrandbits(512)
        X = [sum(1<<j for j in range(512) if (j>>i)&1) & ones for i in range(9)]
        powers, monomials = [], []
        for j in range(10):
            for indices in combinations(range(9),j):
                m = ones
                for i in indices:
                    m &= X[i]
                monomials.append(m)
            powers.append(basis(monomials))
        V = [ones]+X
        prefixes = [V.copy()]
        for t in range(7):
            a = (X[0] if t==0 else V[-1]) & X[t+1]
            V.append(a if trial%3==0 else lin(V,rng) & lin(V,rng))
            prefixes.append(V.copy())
        f = V[-1] & X[-1] if trial%3==0 else lin(quadratics(V).values(),rng)
        D = next(j for j,b in enumerate(powers) if not reduce_bits(b,f))
        if trial%3==0:
            assert D == 9
        for length,W in enumerate(prefixes):
            for j in range(1,9):
                b = powers[j]
                ext = b.copy()
                for w in W:
                    a = reduce_bits(ext,w)
                    if a:
                        ext[a.bit_length()-1] = a
                rj = len(ext)-len(b)
                assert rj+(7-length)+2 >= (D+j-1)//j
                checks += 1
    print("Prefix inequalities", checks)


def freeze(s,rows,fixed):
    n = len(s)
    inc = {j:[] for j in range(n) if j not in fixed}
    for i,row in enumerate(rows):
        prefix = 0
        for j in row:
            if j in inc:
                inc[j].append((i,prefix%3))
            prefix += s[j]
    # Choose colors by conditional expectation, scaled by 3^len(rows).
    def value(colors):
        total = 0
        for uses in inc.values():
            known = [(colors[i]-a)%3 for i,a in uses if i < len(colors)]
            if not known:
                total += 3**(len(rows)-max(0,len(uses)-1))
            elif len(set(known))==1:
                total += 3**(len(rows)-len(uses)+len(known))
        return total
    colors = []
    for _ in rows:
        colors.append(max(range(3),key=lambda c:value(colors+[c])))
    keep = {}
    for j,uses in inc.items():
        bs = {(colors[i]-a)%3 for i,a in uses}
        if len(bs) <= 1:
            keep[j] = next(iter(bs),0)
    assert len(keep) >= len(inc)-3*len(rows)
    equations = basis(sum(1<<j for j in row if j in keep) for row in rows)
    free = sorted(set(keep)-set(equations))
    dim = len(inc)-4*len(rows)
    assert len(free) >= dim > 0
    free = free[:dim]
    def make(x):
        switches = sum(((x>>i)&1)<<j for i,j in enumerate(free))
        for i in sorted(equations):
            switches |= parity(equations[i] & switches)<<i
        assert all(not parity(v & switches) for v in equations.values())
        assert switches.bit_count() >= x.bit_count()
        word = [C3[a] for a in s]
        for j,b in keep.items():
            if (switches>>j)&1:
                word[j] = fold([C3[b],d,C3[-b],word[j]])
        return word
    return dim, make


def overlapping():
    rng = Random(12823)
    n, t, count = 60,7,0
    # a=k=1. The pin is zero. Keep slots 0 and 2 on the left,
    # and slots 0 and 1 on the right, with opposite pin answers.
    for _ in range(64):
        rows = [rng.sample(range(n),9) for _ in range(t)]
        assert len(set().union(*map(set,rows))) < 9*t
        base = None
        for side in range(2):
            s = [(a+side)%3 for a in [0,2]+[1]*(n-2)]
            frozen = [fold(C3[s[j]] for j in row) for row in rows]
            if base is None:
                base = frozen
            assert base == frozen
            dim,make = freeze(s,rows,{0,2} if not side else {0,1})
            for x in [0]+[rng.randrange(1,1<<dim) for _ in range(31)]:
                w = make(x)
                assert [fold(w[j] for j in row) for row in rows] == frozen
                assert int(w[0]==e) == 1-side and w.count(e)==1
                if x:
                    assert generated(*set(w))==60
                count += 1
    print("Overlapping-row assignments", count, "including origins", 128)


def trees():
    count = 0
    for B in range(4,101):
        for m in range(1,(B-2)//2+1):
            flags = [1<<i for i in range(B)]
            used = set()
            def join(u,v):
                assert u & v == 0
                used.add(u | v)
                return u | v
            parts = [join(flags[2*j],flags[2*j+1]) for j in range(m)]
            pairs = set(parts)
            parts += flags[2*m:B-2]
            while len(parts)>1:
                parts = [join(parts[i],parts[i+1]) for i in range(0,len(parts)-1,2)] + (
                         [parts[-1]] if len(parts)%2 else [])
            assert parts==[(1<<(B-2))-1] and len(used)==B-3 and pairs<=used
            w = join(parts[0],flags[-2])
            assert len(used)==B-2 and (w|flags[-1])==(1<<B)-1
            count += 1
    print("Tree counts", count)


def hash_test():
    # Distribution of prefix intersections for random affine forms on 3 bits.
    forms = [sum((parity(i & a)^b)<<i for i in range(8))
             for a in range(8) for b in (0,1)]
    dist = {255:1}
    checked = 0
    for depth in range(1,5):
        nxt = {}
        for u,count in dist.items():
            for a in forms:
                nxt[u & a] = nxt.get(u & a,0)+count
        dist = nxt
        for S in range(1,256):
            if (S.bit_count()-1).bit_length()+1 == depth:
                hits = sum(c for a,c in dist.items() if (a&S).bit_count()==1)
                assert 16*hits >= 3*(16**depth)
                checked += 1
    assert checked == 255
    print("Affine isolation distributions", checked)


def field_test():
    # GF(16) in the basis 1,t,t^2,t^3 modulo t^4+t+1.
    def times(a,b):
        u = 0
        for _ in range(4):
            if b&1:
                u ^= a
            b >>= 1
            a = (a<<1) ^ (0b10011 if a&8 else 0)
        return u
    assert all(times(a,b)!=0 for a,b in product(range(1,16), repeat=2))
    powers = [[1]*16]
    for _ in range(15):
        powers.append([times(a,v) for a,v in enumerate(powers[-1])])
    def coords(y):
        return [sum(((v>>j)&1)<<a for a,v in enumerate(y)) for j in range(4)]
    # Quadratic extension over its 4-element subfield. Check 3 evaluations.
    sub = [v for v in range(16) if powers[4][v] == v]
    t = next(v for v in range(16) if v not in sub)
    rep = {i ^ times(j,t):(i,j) for i,j in product(sub,repeat=2)}
    assert len(sub)==4 and len(rep)==16
    def eval_poly(p,u):
        y = 0
        for c in p[::-1]:
            y = times(y,u)^c
        return y
    points = sub[:3]
    recover = {tuple(eval_poly(p,u) for u in points):eval_poly(p,t)
               for p in product(sub,repeat=3)}
    assert len(recover) == 64
    for a,b in product(rep,repeat=2):
        key = tuple(times(eval_poly(rep[a],u),eval_poly(rep[b],u)) for u in points)
        assert recover[key] == times(a,b)
    # Independence of evaluation rows on all 8-subsets.
    W = [v for y in powers[:8] for v in coords(y)]
    for S in combinations(range(16),8):
        mask = sum(1<<j for j in S)
        assert len(basis(w & mask for w in W))==8
    print("Subfield products", len(rep)**2, "independent 8-subsets", comb(16,8))
    for size in (2,4):
        V = [w for y in powers[:size] for w in coords(y)]
        Q = quadratics(V)
        assert all(not reduce_bits(Q,w) for y in powers[:size**2] for w in coords(y))
        checked = 0
        for k in range(1,size**2+1):
            for S in combinations(range(16),k):
                mask = sum(1<<i for i in S)
                assert any(parity(mask & w) for w in Q.values())
                checked += 1
        print("Field size 16, block", size, "supports detected", checked)


def thinning_bounds():
    checks = 0
    for b in (8,16,32,64,128):
        for size in range(b+1,5*b+1):
            r = (8*size-1).bit_length() - (b.bit_length()-1)
            assert b*(1<<r)<16*size<=2*b*(1<<r)
            # Even truncation for the empty event and factorial tail.
            terms = [comb(size,j) << (r*(b-j)) for j in range(b+1)]
            upper = sum((-1)**j*t for j,t in enumerate(terms)) + terms[-1]
            assert 0 < upper/(1<<(r*b)) <= exp(-b/32)
            checks += 1
    print("Thinning estimates", checks)


def residual_counts():
    count = 0
    for n in (540001,1080001,54000001):
        a,k = (n+119)//120,(n+53999)//54000
        B = (n-2*a-6*(k-1))//9
        for m in {1,(k-1)//9}:
            assert 9*m+1 <= k <= a and 2*m <= B-2
            # Outside the main rows the baseline has a copies of e, a of h^2.
            spare = n-9*B-2*a
            assert spare >= 6*(k-1)
            for raw in (False,True):
                M = (9-int(raw))*B + spare + a-k
                assert M == n-a-k-int(raw)*B
                bound = (M-3*(k-1)+8)//9-2
                assert bound >= ((8*B+8)//9-2 if raw else B-2)
                count += 1
    print("Residual dimension counts", count)


def distance_checks():
    # Test the counting step separately from the group construction.
    allocations = 0
    for a in range(1,10):
        for label in (0,1):
            supports = set()
            for S in combinations(range(2*a),a):
                if (0 in S) != (label==0):
                    continue
                left = sum(1<<j for j in S)
                right = left ^ ((1<<(2*a))-1)
                assert left not in supports and right not in supports
                supports.update((left,right))
                allocations += 1
            assert len(supports) == 2*comb(2*a-1,a-1)
    # M=11, r=1, degree at most one. Every polynomial with P(0)=1.
    M = 11
    even = sum(1<<x for x in range(1<<M) if parity(x)==0)
    cols = [sum(1<<x for x in range(1<<M) if (x>>j)&1) for j in range(M)]
    low = 1<<M
    for a in range(1<<M):
        mask = (1<<(1<<M))-1
        for j,c in enumerate(cols):
            if (a>>j)&1:
                mask ^= c
        off_origin = (mask & even).bit_count()-1
        assert off_origin >= (1<<(M-2))-1
        low = min(low,off_origin)
    assert low == 511
    print("Reserve allocations", allocations, "masked affine functions", 1<<M, "minimum", low)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    group_checks()
    interpolation()
    gate_tests()
    prefix_tests()
    overlapping()
    trees()
    hash_test()
    field_test()
    thinning_bounds()
    residual_counts()
    distance_checks()
