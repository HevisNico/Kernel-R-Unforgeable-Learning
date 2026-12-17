"""Finite tests. Use Python 3.10+ without -O. These checks are independent of cuts.json."""
from itertools import combinations
from functools import lru_cache

def bits(n):
    return (1<<n)-1

def segment(lo,hi):
    return bits(hi)^bits(lo)

def ct(i):
    return i.bit_count()

def patterns(mask):
    t=mask
    while True:
        yield t
        if not t:
            break
        t=(t-1)&mask

def geometry():
    total=0
    for n in range(3,10):
        I=bits(n)
        for A in range(I+1):
            X=ct(A)
            for B in range(I+1):
                h=X+ct(B)
                if h>n:
                    continue
                U,V=I^A,I^B
                P=min(v+ct(U&(V>>v))//2 for v in range(n))
                i=n-(V.bit_length())
                j=(U&-U).bit_length()-1 if U else n
                w=ct(A&segment(n-i,n))
                g=ct(B&bits(j))
                assert i+j<=n and w+g<=h//2
                assert X>=j+w and ct(B)>=i+g
                E=F=I
                for r in range(n):
                    E &= I^(V>>r)
                    F &= I^((U<<r)&I)
                    if r<P:
                        continue
                    e,f=ct(E),ct(F)
                    a,b=ct(E&A),ct(F&B)
                    assert 2*P+1 >= n-h+max(a,b,w+g)
                    assert e-i>=a-w>=0 and f-j>=b-g>=0
                    assert ct(A)>=f+r*(f>j) and ct(B)>=e+r*(e>i)
                    if e==i and f==j:
                        assert a+b+e+f<=h
                    if 3*r==h:
                        assert min(a+b,b+max(e-r,0),a+max(f-r,0))<=r
                    total+=1
    print("Shifted matches, run and tail checks",total)

def walsh(v):
    w=list(v)
    i=1
    while i<len(w):
        for j in range(len(w)):
            if not (j&i):
                w[j],w[j+i]=w[j]+w[j+i],w[j]-w[j+i]
        i*=2
    return w

@lru_cache(maxsize=16384)
def optimum(values,d):
    # Return |cube|^2 times the maximum L2 energy of leaf means.
    if d==0:
        return sum(values)**2
    if 1<<d==len(values):
        return len(values)*sum(x*x for x in values)
    best=0
    for b in range(len(values).bit_length()-1):
        left=tuple(v for i,v in enumerate(values) if not (i>>b&1))
        right=tuple(v for i,v in enumerate(values) if i>>b&1)
        best=max(best,2*(optimum(left,d-1)+optimum(right,d-1)))
    return best

def spectra():
    count=dp=0
    for n in range(2,6):
        N=1<<n
        for J in range(N):
            cols=sorted(patterns(J))
            size=len(cols)
            for k in range(1,n+1):
                for ell in (0,1):
                    sq=[0]*size
                    for y in range(1<<ell,N,2<<ell):
                        for t in range(N):
                            z=tuple((1<<k)*int((t+x*y)%N<(N>>k))-1 for x in cols)
                            w=walsh(z)
                            for i,c in enumerate(w):
                                sq[i]+=c*c
                            if n<=4:
                                for d in range(ct(J)+1):
                                    assert optimum(z,d)<=sum(c*c for i,c in enumerate(w) if ct(i)<=d)
                                    dp+=1
                    for val in sq:
                        assert val <= N*(N>>(ell+1))*size*(2<<(k+ell))
                        count+=1
    print("Individual Walsh second moments",count)
    print("Adaptive decision tree projection checks",dp)
def check_orthogonality():
    # The character sum vanishes exactly by antipodal pairing.
    tests=0
    for n in range(1,8):
        N=1<<n
        for h in range(1,N):
            v=(h & -h).bit_length()-1
            for M in range(1,1<<(n-v)):
                Y=sum(1<<(n-1-i-v) for i in range(n-v) if M>>i&1)
                for dx in {abs(x-z) for x in patterns(M) for z in patterns(M) if x!=z}:
                    counts=[0]*N
                    for y in patterns(Y):
                        counts[h*dx*y%N]+=1
                    assert counts[:N//2]==counts[N//2:]
                    tests+=1
    print('Off-diagonal character sums',tests)

def approx(n,w,x,y):
    a=window=0
    for i in range(n):
        window=(window>>1)|(((x>>i)&1)<<(w-1))
        if (y>>(n-1-i))&1:
            a=(a+window)&bits(w)
    return a>>(w-1)

def check_scan():
    tests=0
    for n in range(1,9):
        N=1<<n
        for w in range(1,n+1):
            errors=0
            for x in range(N):
                for y in range(N):
                    a=approx(n,w,x,y)
                    b=sum((x % (2<<i) << w)//(2<<i) for i in range(n) if y>>(n-1-i)&1)
                    assert a==(b>>(w-1))&1
                    assert (x*y*(1<<w)-b*N)%(N<<w)<n*N
                    errors += a != ((x*y>>(n-1))&1)
                    tests+=1
            assert errors <= (2*n*N*N>>w)+(n+2)*N
            if w==n:
                assert errors==0
    print('Reflected scan input/precision checks',tests)


def cyclic_windows():
    # A cyclic interval in a support may wrap or cross gaps in the support.
    # Check every read mask inside every support.
    trials = 0
    for n in range(1,11):
        for support in range(1,1<<n):
            digits = [1<<t for t in range(n) if (support>>t)&1]
            e = len(digits)
            windows = [0]*e
            components = ct(support & ~(support<<1))
            for r in range(1,e+1):
                for left in range(e):
                    windows[left] |= digits[(left+r-1)%e]
                    mask = windows[left]
                    assert ct(mask)==r and not (mask & ~support)
                    assert ct(mask & ~(mask<<1)) <= components+1
                for read in patterns(support):
                    hits = [ct(read & mask) for mask in windows]
                    a = ct(read)
                    assert sum(hits) == r*a
                    assert e*(a-max(hits)) <= a*(e-r)
                    # Compare to the earlier exponent e(e-r)/(2e-a).
                    assert a*(e-r)*(2*e-a) <= e*e*(e-r)
                    trials += 1
    print("Cyclic windows on supports and read masks",trials)


def tail_cost(n,A,B,info,r):
    # Scaled by a common denominator divisible by all lengths up to 7.
    i,j,w,g = info
    u = ct(A & segment(n-i,max(n-i,n-r)))
    v = ct(B & segment(min(j,r),j))
    def uncovered(R):
        return min(ct(R & ~segment(t,t+r)) for t in range(n-r+1))
    return min(420*(w+g),420*(g+uncovered(A & segment(n-i,n))),
               420*(w+uncovered(B & bits(j))),420*(g+u),420*(w+v),
               420*max(i+j-r,min(w,g)),
               420*g+(420//max(i,1))*w*max(i-r,0),
               420*w+(420//max(j,1))*g*max(j-r,0))


def variable_cut():
    # Check every single-bit extension of read sets, including h>n.
    # No order assumptions enter these tests.
    trials = pairs = 0
    for n in range(2, 8):
        I = bits(n)
        def ends(A,B):
            U,V = I^A,I^B
            i = n - V.bit_length()
            j = (U & -U).bit_length()-1 if U else n
            w,g = ct(A & segment(n-i,n)), ct(B & bits(j))
            return i,j,w,g

        # Test all smaller precisions after a single query, even when
        # a long run becomes an end run in one step.
        info = {}
        for A in range(I+1):
            for B in range(I+1):
                ijwg = ends(A,B)
                p = min(l+ct((I^A)&((I^B)>>l))//2 for l in range(n))
                costs = [tail_cost(n,A,B,ijwg,r) for r in range(n+1)]
                info[A,B] = p,costs
        for A in range(I+1):
            for B in range(I+1):
                h = ct(A)+ct(B)
                i,j,w,g = ends(A,B)
                if i+j <= n:
                    assert 2*(w+g) <= h
                    assert ct(A & (bits(j) | segment(n-i,n))) == j+w
                    assert ct(B & (bits(j) | segment(n-i,n))) == i+g
                else:
                    assert max(w,g) <= h-n
                for k in range(n):
                    for C,D in [(A | (1 << k), B), (A, B | (1 << k))]:
                        if C == A and D == B:
                            continue
                        ii,jj,ww,gg = ends(C,D)
                        assert i <= ii and j <= jj and w <= ww and g <= gg
                        assert h+1-min(ww,gg) <= h-min(w,g)+1
                        p,old = info[A,B]
                        pp,new = info[C,D]
                        assert pp<=p
                        for r,y in enumerate(new):
                            assert min(new[:r+1]) >= old[r]
                            pairs += r+1
                        if i+j<=n and w+g >= h+1-(n-1):
                            assert ii+jj<=n
                        trials += 1
    print("End counts and single-bit transitions", trials)
    print("Transitions with nonincreasing precision",pairs)


def matched_middle():
    # Coordinates are reflected only in the second word. Try every eligible
    # pair of end lengths, including shorter lengths than the actual runs.
    count = 0
    for n in range(2,8):
        mask = bits(n)
        for A in range(mask+1):
            for B in range(mask+1):
                U,V = mask^A,mask^B
                for i in range(n-V.bit_length()+1):
                    P = segment(n-i,n)
                    W = ct(P&A)
                    for j in range(n-i+1):
                        if U & bits(j):
                            break
                        G = ct(B&bits(j))
                        mid = segment(j,n-i)
                        m0 = n-ct(A)-ct(B)+W+G
                        for D in patterns(mid&B):
                            L0 = n-i-j-ct(D)
                            runs = ct(D & ~(D<<1))
                            assert m0 <= L0
                            for shift in range(n):
                                matches = U & (V>>shift)
                                lost = ct(D & bits(j+shift))
                                overlap = ct((D>>shift)&mid&A)
                                assert ct(matches) >= m0-shift+lost+overlap
                                adjacent = ct(matches & (matches>>1))
                                assert adjacent >= 2*m0-L0-shift-runs-1
                                count += 1
    print("Shifted middle matches and adjacencies",count)


def joint_shifts():
    # The independent interval offset should give precisely a uniform shift
    # for either allowed valuation of the low multiplier.
    trials = 0
    for n in range(3,9):
        N = 1<<n
        for r in range(2,n+1):
            for k in range(1,r):
                for x0 in range(N):
                    if x0%4 == 0:
                        continue
                    hist = [0]*N
                    for y in range(1<<r):
                        base = x0*(y<<(n-r))
                        for offset in range(1<<(n-k)):
                            hist[(base-offset)&(N-1)] += 1
                    assert min(hist) == max(hist) == 1<<(r-k)
                    trials += 1
    print("Joint shift laws for valuations zero and one",trials)


def joint_spectra():
    # The low i bits of the Walsh index belong to the u group. Sum over
    # every x0 for an exact identity, then restrict to valuation <= 1.
    trials = 0
    for n in range(3,6):
        N = 1<<n
        for r in range(2,n+1):
            for i in range(n-r+1):
                for J in patterns(segment(i,n-r)):
                    cube = [(y,u) for y in sorted(patterns(J))
                            for u in range(1<<i)]
                    size = len(cube)
                    for k in range(1,r):
                        sq, kept = [0]*size, [0]*size
                        samples = selected = 0
                        for x0 in range(1<<(n-i)):
                            for y0 in range(1<<i):
                                values = [(x0*y+((u*y0)<<(n-i)))&(N-1)
                                          for y,u in cube]
                                for t in range(N):
                                    g = [(1<<k)*int((v+t)%N < (N>>k))-1
                                         for v in values]
                                    for a,z in enumerate(walsh(g)):
                                        sq[a] += z*z
                                        if x0%4:
                                            kept[a] += z*z
                                    samples += 1
                                    selected += int(x0%4 != 0)
                        assert 4*selected == 3*samples
                        for a,total in enumerate(sq):
                            # Valuation l has energy 2^(k-l-1). The u
                            # average vanishes unless the character is
                            # supported on its low max(i-l,0) bits.
                            predicted = 0
                            for l in range(k):
                                b = max(i-l,0)
                                if (a & bits(i)) < (1<<b):
                                    predicted += 1<<(k-l-1+i-b)
                            assert total == predicted*size*samples
                            assert 3*kept[a] <= 2*k*(1<<k)*size*selected
                            trials += 1
    print("Joint Walsh identities and restricted bounds",trials)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    geometry()
    spectra()
    check_orthogonality()
    check_scan()
    cyclic_windows()
    variable_cut()
    matched_middle()
    joint_shifts()
    joint_spectra()
    print("PASS. Finite checks do not prove the asymptotic statements.")
