"""Finite controls for eight or nine differences. Python 3.12, standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def choices():
    counts = Counter()
    for j,p,q in product(range(4),range(5),range(5)):
        if (j==2 and p+q>4) or (j==3 and p+q>1):
            continue
        a,b = sorted((9-p-j,9-q-j))
        if j==1 and p==q==4:
            assert a==b==4
            counts["eight"] += 1
        elif j==2 and {p,q}=={0,4}:
            assert (a,b)==(3,7)
            counts["compensated"] += 1
        else:
            assert a>=4 and b>=5
            counts["ordinary"] += 1
    assert counts=={"eight":1,"compensated":2,"ordinary":65}
    # Count potential interactions by column sets. L and R are distinguished
    # from outside names, even if they have the same column sets.
    totals = []
    for d in (8,9):
        allcols = (1<<d)-1
        left,right = 15,allcols^15
        masks = [v for v in range(allcols+1) if v.bit_count()<=4]
        pairs = [(x,y) for x,y in combinations(masks,2) if (x|y)==allcols]
        mixed = [(x,y) for x in (left,right) for y in masks if (x|y)==allcols]
        assert len(pairs)==(35 if d==8 else 0)
        assert set(mixed)==({(left,right),(right,left)} if d==8 else {(right,left)})
        totals.append(len(pairs)+len(mixed))
    print("Local types",sum(counts.values()),sorted(counts.items()),"rectangles",totals)


def xor_rank(rows):
    basis = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def schur():
    calls = leaves = 0
    def sub(I):
        for v in range(1<<len(I)):
            yield tuple(i for j,i in enumerate(I) if (v>>j)&1)
    def visit(A,B,I,J,P,Q):
        nonlocal calls,leaves
        calls += 1
        mask = sum(1<<j for j in Q)
        assert xor_rank(A[i]&mask for i in P)==len(P)==len(Q)
        cols = sum(1<<j for j in J)
        assert xor_rank((A[i]^B[i])&cols for i in I)<=len(P)
        pivots = [(i,j) for i in I for j in J if B[i]&(1<<j)]
        if not pivots:
            leaves += 1
            assert xor_rank(A[i]&cols for i in I)<=len(P)
        for i,j in pivots:
            S = tuple(r^B[i] if r&(1<<j) else r for r in B)
            for U in sub(tuple(k for k in I if k!=i)):
                for V in sub(tuple(k for k in J if k!=j)):
                    visit(A,S,U,V,P+(i,),Q+(j,))
    for A in product(range(8),repeat=3):
        visit(A,A,tuple(range(3)),tuple(range(3)),(),())
    print("Binary matrices 512, pivot histories",calls,"terminal",leaves)


def phase_identity():
    count = 0
    for d in range(6):
        w = 1<<d
        signs = [[1-2*((a&b).bit_count()%2) for b in range(w)] for a in range(w)]
        for a,b in product(range(w),repeat=2):
            assert sum(signs[s][t]*signs[s][a]*signs[t][b]
                       for s,t in product(range(w),repeat=2))==w*signs[a][b]
            count += 1
    print("Bilinear Fourier identities",count)


def group_differences():
    group = [p for p in permutations(range(5))
             if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2==0]
    idx = {p:i for i,p in enumerate(group)}
    mul = [[idx[tuple(a[i] for i in b)] for b in group] for a in group]
    inv = [row.index(0) for row in mul]
    def prod(xs):
        a = 0
        for x in xs:
            a = mul[a][x]
        return a
    def solve(x,t,w,forward):
        if forward:
            return mul[inv[mul[x][t]]][w]
        return mul[w][inv[mul[t][x]]]
    count = 0
    for x,t,f in product(range(60),range(60),(False,True)):
        values = set()
        for c in range(60):
            w = prod((x,t,c) if f else (c,t,x))
            assert solve(x,t,w,f)==c
            values.add(w)
            count += 1
        assert len(values)==60
    assert count==432000
    print("Ordered compensations",count)

    rng = Random(24709)
    def letter():
        return rng.randrange(60)
    def block(target,first):
        # Nine letters with product target. The first is prescribed.
        row = [first]+[letter() for _ in range(7)]
        row.append(mul[inv[prod(row)]][target])
        assert prod(row)==target
        return row
    corners = Counter()
    nonzero = Counter()
    for mode in ("eight","ordinary","compensated","two ports"):
        d = 8 if mode=="eight" else 9
        for test in range(16):
            vals = [(letter(),letter()) for _ in range(d)]
            lhs = [letter() for _ in range(5)]
            rhs = [letter() for _ in range(9-(d-4))]
            forward = bool(test%2)
            X = vals[3]
            if mode=="two ports":
                target = letter()
                X = [block(target,v)[1] for v in vals[3]]
            t,w = letter(),letter()
            comp = [solve(v,t,w,forward) for v in X]
            ctarget = letter()
            C = [block(ctarget,c) for c in comp]
            table = [0]+[rng.getrandbits(59)<<1 for _ in range(59)]
            def bil(a,b):
                return (table[a]>>b)&1
            def eval_pair(mask):
                y = [v[(mask>>i)&1] for i,v in enumerate(vals)]
                u = prod([y[0],lhs[0],y[1],lhs[1],y[2],lhs[2],y[3]]+lhs[3:])
                if mode in ("compensated","two ports"):
                    bit = (mask>>3)&1
                    x,c = X[bit],C[bit][0]
                    triple = [x,t,c] if forward else [c,t,x]
                    v = prod(y[4:6]+triple+[rhs[0]]+y[6:])
                    assert v==prod(y[4:6]+[w,rhs[0]]+y[6:])
                else:
                    v = prod(y[4:6]+rhs+y[6:])
                return u,v,y
            left = [eval_pair(i)[0] for i in range(16)]
            right = [eval_pair(i<<4)[1] for i in range(1<<(d-4))]
            expected = sum(bil(a,b) for a,b in product(left,right))%2
            # Additional factors missing at least one column, including
            # two unary factors from the expansion of a nuisance rectangle.
            L,R = [rng.getrandbits(60) for _ in range(2)]
            actual = 0
            for mask in range(1<<d):
                a,b,y = eval_pair(mask)
                assert a==left[mask&15] and b==right[mask>>4]
                z1,z2 = prod(y[0:4]),prod(y[4:8])
                extra = ((L>>z1)^(R>>z2))&1
                extra ^= bil(a,prod(y[4:7]))^bil(prod(y[:3]),b)
                extra ^= C[(mask>>3)&1][8]&1
                actual ^= bil(a,b)^extra
                corners[mode] += 1
            assert actual==expected
            nonzero[mode] += actual
    print("64 cubes, corners",sorted(corners.items()),"nonzero",sorted(nonzero.items()))
    assert all(0<nonzero[k]<16 for k in corners)


def local_rank():
    # A tag and five external bits. On each tag exactly one point is positive.
    # Vanishing on the other 31 points forces any degree below five to vanish.
    x = [sum(1<<z for z in range(64) if (z>>i)&1) for i in range(6)]
    full = (1<<64)-1
    P = (1<<31)|(1<<63)
    N = full^P
    base = [full]+x
    def survivors(V):
        basis = {}
        bad = 0
        for a in V:
            for b in V:
                v = a&b
                while v&N:
                    j = (v&N).bit_length()
                    if j not in basis:
                        basis[j] = v
                        break
                    v ^= basis[j]
                if not v&N:
                    bad |= v
        return P&~bad
    def extra(V,tag):
        return xor_rank(f&tag&N for f in V)-xor_rank(f&tag&N for f in base)
    rng = Random(414)
    tested = protected = 0
    for t in range(200):
        V = base.copy()
        # A long prefix has no additional effect on one of the two fibers.
        s = x[5] if t%2 else full^x[5]
        for j in range(9):
            V.append(s & rng.choice(V))
            V.append(V[-1]&rng.choice(V))
        V.extend([x[0]&x[1],x[2]&x[3]])
        for _ in range(3):
            H = survivors(V)
            for tag in (s,full^s):
                tested += 1
                if extra(V,tag)<=2:
                    protected += 1
                    assert (P&tag)==(H&tag)
            V.append(rng.choice(V)&rng.choice(V))
    V = base+[x[0]&x[1],x[2]&x[3]]
    assert survivors(V)==P
    V.append(V[-2]&V[-1])
    assert survivors(V)==0
    print("Local rank cases",tested,"protected by rank",protected,"sharp cost 3")


def chebyshev():
    # Exact coefficients in the normalized variable y = number of hits / M.
    cases = 0
    for m in (2,3,7,16,63):
        a,b = Fraction(m+1,m-1),Fraction(-2*m,m-1)
        p,q = [Fraction(1)],[a,b]
        for d in range(1,21):
            assert sum(abs(v) for v in q)<=15**d
            assert q[0]>=1
            for t in range(m+1):
                y = Fraction(t,m)
                z = sum(c*y**i for i,c in enumerate(q))
                assert z==q[0] if not t else abs(z)<=1
                cases += 1
            r = [Fraction(0)]*(len(q)+1)
            for i,v in enumerate(q):
                r[i] += 2*a*v
                r[i+1] += 2*b*v
            for i,v in enumerate(p):
                r[i] -= v
            p,q = q,r
    print("Chebyshev grid tests",cases)


def fiber_checks():
    # Binary surrogate. Two disjoint three-bit products are fixed by parity.
    # Of the other bits, bit 6 is the pin. Test a character on positions
    # 0,3,7 by directly counting balanced words and by polynomial convolution
    # of the three independent block contributions and the pin.
    def conv(A,B):
        out = [0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                out[i+j] += a*b
        return out
    def parity(z):
        return z.bit_count()%2
    checks = 0
    for u,v,pin in product(range(2),repeat=3):
        words = [z for z in range(1<<12) if z.bit_count()==6 and
                 parity(z&7)==u and parity(z&56)==v and (z>>6)&1==pin]
        assert words
        for char in range(8):
            poly = [0]*pin+[1]
            for j,(width,value) in enumerate(((3,u),(3,v),(5,None))):
                term = [0]*(width+1)
                for w in range(1<<width):
                    if value is None or value==parity(w):
                        term[w.bit_count()] += (-1)**((w&1)&(char>>j))
                if (char>>j)&1:
                    assert sum(term)==0
                poly = conv(poly,term)
            target = (char&1)|((char&2)<<2)|((char&4)<<5)
            assert poly[6]==sum((-1)**parity(z&target) for z in words)
            checks += 1
    print("Fixed block, pin and character cases",checks)


def predictions():
    # Four independent fair bits and two products. Check all affine vector
    # proposals including those mixing both pairs, and the sharp upper bound.
    x = [sum(1<<z for z in range(16) if z&(1<<i)) for i in range(4)]
    full = (1<<16)-1
    A = [0]
    for v in x+[full]:
        A += [a^v for a in A]
    w = [x[0]&x[1],x[2]&x[3]]
    counts = [16-((w[0]^a)|(w[1]^b)).bit_count() for a,b in product(A,repeat=2)]
    assert Fraction(max(counts),16)==Fraction(3,4)**2
    # Allow one predicted product. On any active branch the proposal is affine.
    # Verify a triangular three-product trace by substituting the candidate bits.
    rng = Random(891)
    trials = 0
    for _ in range(256):
        a,b = rng.choice(A),rng.choice(A)
        q = a&b
        pred = [rng.choice(A)^(q if rng.randrange(2) else 0) for _ in range(3)]
        actual = [x[0]&x[1]]
        actual.append((x[2]^actual[0])&x[3])
        actual.append((x[0]^actual[1])&(x[2]^actual[0]))
        for z in range(16):
            val = lambda v:(v>>z)&1
            g,h,j = map(val,pred)
            d,e,f,k = map(val,x)
            verified = g==d*e and h==(f^g)*k and j==(d^h)*(f^g)
            assert verified==all(val(v)==val(w) for v,w in zip(pred,actual))
            assert val(q)==val(a)*val(b)
            trials += 1
    print("Affine lists, individual predictions",len(counts),"best mass",Fraction(max(counts),16),
          "substitution checks",trials)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    choices()
    schur()
    phase_identity()
    group_differences()
    local_rank()
    chebyshev()
    fiber_checks()
    predictions()
