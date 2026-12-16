"""Finite checks for A cubic word beyond twice the independence.

Run with Python 3.10+ and assertions enabled. These examples test proof
steps using exact arithmetic. They do not prove the asymptotic theorem.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache, reduce
from itertools import combinations, product
from math import comb, isqrt, prod
from operator import xor
from random import Random


def fwht(f):
    a = list(f)
    h = 1
    while h < len(a):
        for i in range(len(a)):
            if not i & h:
                x, y = a[i], a[i+h]
                a[i], a[i+h] = x+y, x-y
        h *= 2
    return a


def lp_test():
    # Keep expressions as pairs of integers representing x+y*sqrt(db).
    tested = coefficients = 0
    for b in range(2, 13):
        for d in range(1, b//2+1):
            q = d*b
            def nn(x,y):
                if x < 0:
                    return y >= 0 and x*x <= q*y*y
                return y >= 0 or x*x >= q*y*y
            wt = [x.bit_count() for x in range(1 << b)]
            # b**d R has integral coefficients in the quadratic ring.
            raw = [b**(d-j) * q**(j//2) if j<=d else 0 for j in wt]
            r0 = fwht(c if j%2==0 else 0 for j,c in zip(wt,raw))
            r1 = fwht(c if j%2==1 else 0 for j,c in zip(wt,raw))
            p0,p1 = [],[]
            for j,x,y in zip(wt,r0,r1):
                X = b-2*j
                a,c = x*x+q*y*y, 2*x*y
                # (2X-sqrt(db)) times (b**d R)**2
                p0.append(2*X*a-q*c)
                p1.append(2*X*c-a)
                if 2*X <= isqrt(q):
                    assert nn(-p0[-1], -p1[-1])
            f0,f1 = fwht(p0),fwht(p1)
            assert all(nn(x,y) for x,y in zip(f0,f1))
            assert nn(f0[0], f1[0]-(1<<b)*b**(2*d))
            assert r0[0] == sum(comb(b,j)*b**(d-j)*q**(j//2)
                               for j in range(0,d+1,2))
            tested += 1
            coefficients += len(f0)
    print(f"Cube polynomial: {tested} parameter pairs and {coefficients:,} coefficients.")


def mul(a,b,mod):
    s = 0
    while b:
        if b&1:
            s ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == mod.bit_length():
            a ^= mod
    return s


def cube(a,mod):
    return mul(a,mul(a,a,mod),mod)


def trace(a,mod):
    s = 0
    for _ in range(mod.bit_length()-1):
        s ^= a
        a = mul(a,a,mod)
    assert s in (0,1)
    return s


def trace_check():
    count = 0
    for mod in (11,19,37,67,131):
        q = 1<<(mod.bit_length()-1)
        g = [1-2*trace(mul(cube(x,mod),mul(mul(x,x,mod),mul(x,x,mod),mod),mod),mod)
             for x in range(q)]
        assert max(map(abs,fwht(g)))**2 <= 36*q
        for h in range(q):
            first = [x*g[i^h] for i,x in enumerate(g)]
            second = [sum(x*first[i^k] for i,x in enumerate(first)) for k in range(q)]
            assert set(second) <= {-q,0,q}
            if h:
                assert sum(bool(a) for a in second)<=16
            count += q
    print(f"Cubic phase: checked {count:,} second differences in five fields.")


def affine_example():
    # A finite instance of the block idea, using smaller constants.
    n,t = 8,74
    sizes = [(6,67),(5,37),(4,19)]
    m = sum(1<<l for l,_ in sizes)
    def row(v):
        word = 0
        for ell,mod in sizes:
            q = 1<<ell
            a,c = v&(q-1),v>>ell
            assert c < q
            segment = sum(trace(mul(a,z,mod)^mul(c,cube(z,mod),mod),mod)<<z
                          for z in range(q))
            if v:
                assert (q-2*segment.bit_count())**2 <= 4*q
            word = (word<<q) ^ segment
        return word
    def parity(x):
        return x.bit_count() & 1
    P = [row(1<<i) for i in range(n)]
    H = [(1<<i)^(p<<n)^(p<<(n+m)) for i,p in enumerate(P)]
    weights = []
    for v in range(1,1<<n):
        h = reduce(xor,(h for j,h in enumerate(H) if v>>j&1),0)
        assert h == v^(row(v)<<n)^(row(v)<<(n+m))
        weights.append(h.bit_count())
    assert min(weights)>t
    def decode(z):
        return sum(parity(h&z)<<i for i,h in enumerate(H))
    for j in range(2*m):
        e = 1<<(n+j)
        w = e ^ decode(e)
        assert decode(w)==0
    for x in range(1<<n):
        assert decode(x ^ ((((1<<(2*m))-1)<<n) if x&1 else 0)) == x
    print(f"Affine construction: b={n+2*m}, t={t}, minimum distance {min(weights)}, "
          f"{1<<n} indices recovered.")


def opposite_corners():
    """Exhaust the two translations, including the zero-direction fibres.

    t=4, M=1. Use four independent 2-bit shifts and their XOR. The five
    addresses together determine x by XOR and parameterize (x,u) bijectively.
    I={0,1}, J={2,3}, K empty, and P can also use the fifth address.
    """
    def digits(z):
        return tuple((z>>(2*j))&3 for j in range(5))
    Y = [digits(w) for w in range(1024)]
    X = [reduce(xor,y) for y in Y]
    for cols in combinations(range(5),4):
        assert len({(x,*(y[i] for i in cols)) for x,y in zip(X,Y)})==1024
    left = [[z for z in range(1024) if X[z]==h and not z&15] for h in range(4)]
    right = [[z for z in range(1024) if X[z]==h and not z&240] for h in range(4)]
    g = [1,1,1,-1]
    deriv_mean = [[F(sum(g[x]*g[x^h]*g[x^k]*g[x^h^k] for x in range(4)),4)
                   for k in range(4)] for h in range(4)]
    eta = sum(abs(v) for row in deriv_mean for v in row)/16
    assert eta == 1 and any(v < 0 for row in deriv_mean for v in row)
    squares = 0
    for biased in (False,True):
        def read(j,v):
            if biased:
                return 1-2*int(v==j%4)
            return 1-2*(v&1)
        Z = [[read(j,v) for j,v in enumerate(y)] for y in Y]
        P = [3+sum(a*v for a,v in zip((1,-3,4,2,5),z)) for z in Z]
        norm2 = F(sum(p*p for p in P),1024)
        # With deterministic zero lifts the product of squared factors
        # can cost a fourth moment instead of a squared second moment.
        assert F(sum(p**4 for p in P),1024) > norm2**2
        corr = F(sum(g[x]*prod(z[:4])*p for x,z,p in zip(X,Z,P)),1024)
        assert corr and corr**4 <= eta*norm2**2
        square_total = F(0)
        for h,k in product(range(4),repeat=2):
            diag1 = diag2 = four = signed = samples = 0
            for p,q in product(left[h],right[k]):
                inner = [0]*4
                for w,value in enumerate(P):
                    a,b = value*P[w^p^q], P[w^p]*P[w^q]
                    diag1 += a*a
                    diag2 += b*b
                    inner[X[w]] += a*b
                # Fixed translations, before the mean over the fibres.
                assert len(set(inner))==1
                four += sum(inner)
                signed += sum(v*g[x]*g[x^h]*g[x^k]*g[x^h^k]
                              for x,v in enumerate(inner))
                samples += 1024
            assert F(diag1,samples) == F(diag2,samples) == norm2**2
            assert abs(four) <= diag1
            assert signed == deriv_mean[h][k]*four
            square_total += F(signed,16*samples)
            squares += samples
        assert corr**4 <= square_total <= eta*norm2**2
    print(f"Opposite corners: {squares:,} squares, balanced and biased reads.")


def kernel(columns):
    pivots, basis = {}, []
    for i, x in enumerate(columns):
        v = 1 << i
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = (x, v)
                break
            u, w = pivots[k]
            x, v = x ^ u, v ^ w
        if x == 0:
            basis.append(v)
    return basis


def field_instance(n, t, b):
    """Evaluate t independent coefficients at b points in GF(8)."""
    N = 1 << n
    assert n == 3 and b < N
    powers = []
    for z in range(1, b+1):
        col = [z]
        for _ in range(1, t):
            col.append(mul(col[-1], z, 11))
        powers.append(col)
    shifts = [tuple(reduce(xor, (mul(a, v, 11) for a,v in zip(col, seed)))
                    for col in powers) for seed in product(range(N), repeat=t)]
    for J in combinations(range(b), t):
        assert len({tuple(row[j] for j in J) for row in shifts}) == N**t
    unit_rows = [shifts[1 << k] for k in range(t*n)]
    columns = [sum(((row[j] >> k) & 1) << h for h, row in enumerate(unit_rows))
               for j in range(b) for k in range(n)]
    words = [0]
    for v in kernel(columns):
        words += [x ^ v for x in words]
    code = [tuple((word >> (j*n)) & (N-1) for j in range(b)) for word in words]
    assert len(code) == N**(b-t)
    assert all(sum(x != 0 for x in w) > t for w in code[1:])
    return shifts, code


def spectrum(table):
    """Squared projection of each nontrivial character onto table outputs."""
    N = len(table)
    masses = Counter(table)
    law = [F(0)]
    for v in range(1,N):
        signs = Counter()
        for x,z in enumerate(table):
            signs[z] += (-1)**((v & x).bit_count())
        law.append(sum(F(signs[z]**2, N*m) for z,m in masses.items()))
    assert sum(law) == len(masses)-1 and max(law) <= 1
    return law


@cache
def power_interval(x, t, s):
    """Bracket x^(t/s) to 80 binary places without floating point."""
    scale = 1 << 80
    p, q = (x.numerator**t)*scale**s, x.denominator**t
    lo, hi = 0, scale+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**s*q <= p:
            lo = mid
        else:
            hi = mid
    # Keep rational roots such as 1/7 exact in equality cases.
    candidate = F(lo,scale).limit_denominator(1<<32)
    if candidate**s == x**t:
        return candidate, candidate
    return F(lo,scale), F(lo + int(lo**s*q != p),scale)


def fourier_tests():
    rng = Random(210)
    count = pairs = bins = exact = 0
    N = 8
    for t,b,q in [(2,4,2), (3,6,2), (2,5,2), (3,7,2)]:
        shifts, code = field_instance(3, t, b)
        for rep in range(10):
            # Surjective tables with arbitrary fibre sizes including singletons.
            tables = []
            for j in range(b):
                tab = list(range(q)) + [rng.randrange(q) for _ in range(N-q)]
                if rep == 0:
                    tab = [0]*(N-q) + list(range(q))
                if rep == 1:
                    tab = [0,1]*(N//2)
                rng.shuffle(tab)
                tables.append(tab)
            masses = [Counter(tab) for tab in tables]
            laws = [spectrum(tab) for tab in tables]
            g = [(-1)**int((x & 3) == 3) for x in range(N)]
            M2 = max(F(sum(v*(-1)**((a & x).bit_count())
                           for x,v in enumerate(g)), N)**2 for a in range(N))
            assert M2 == F(2,N)
            hist = Counter()
            for row in shifts:
                for x in range(N):
                    z = tuple(tab[x ^ v] for tab,v in zip(tables,row))
                    hist[z] += g[x]
                    pairs += 1
            denom = N*len(shifts)
            # This computes the squared norms in the product basis by
            # projecting onto coordinate sets and applying Mobius inversion.
            energy = []
            for mask in range(1 << b):
                J = [j for j in range(b) if mask >> j & 1]
                partial = Counter()
                for z, weight in hist.items():
                    partial[tuple(z[j] for j in J)] += weight
                energy.append(sum(F(v*v*N**len(J), denom**2 *
                                    prod(masses[j][a] for j,a in zip(J,z)))
                                  for z,v in partial.items()))
            for j in range(b):
                for mask in range(1 << b):
                    if mask & (1 << j):
                        energy[mask] -= energy[mask ^ (1 << j)]
            assert min(energy) >= 0
            for mask in range(1 << b):
                if 0 < mask.bit_count() <= t:
                    assert energy[mask] == 0
            assert F(sum(abs(v) for v in hist.values()), denom)**2 <= sum(energy)
            lower = [F(0)]*(1 << b)
            upper = [F(0)]*(1 << b)
            lower[0] = upper[0] = 1
            holder = [F(0)]*(1 << b)
            for w in code[1:]:
                mask = sum((x != 0) << j for j,x in enumerate(w))
                P = prod(law[x] for law,x in zip(laws,w) if x)
                lo, hi = power_interval(P,t,mask.bit_count())
                holder[mask] += power_interval(P,mask.bit_count()-t,mask.bit_count())[1]
                lower[mask] += lo
                upper[mask] += hi
            for m, v in enumerate(energy):
                assert holder[m] <= 1
                assert v <= M2*upper[m]
                # The rounded-down bound is already sufficient in these cases.
                assert v <= M2*lower[m]
                bins += 1
                exact += (v == M2*lower[m] and v != 0)
            count += 1
    print(f"Compared {bins:,} support energies on {count} instances "
          f"with {pairs:,} index-seed pairs and {exact} positive tight bounds.")


def full_ball():
    """Nonempty K, t=5, b=7, M=1. Optimize over every linear correction."""
    t,b,n = 5,7,3
    shifts,_ = field_instance(n,t,b)
    # On GF(8), x^7 is one off zero and the trace of one is one.
    g = [1]+[-1]*7
    eta = F(sum(abs(sum(g[x]*g[x^h]*g[x^k]*g[x^h^k] for x in range(8)))
                for h,k in product(range(8), repeat=2)),8**3)
    assert eta == F(22,64)
    cases = positive = 0
    rng = Random(713)
    for biased in (False,True):
        tabs = []
        for j in range(b):
            ones = (1+j%7) if biased else 4
            tabs.append(rng.sample([1]*ones+[0]*(8-ones),8))
        hist = [0]*(1<<b)
        for x in range(8):
            for row in shifts:
                z = sum(tab[x^v]<<j for j,(tab,v) in enumerate(zip(tabs,row)))
                hist[z] += g[x]
        raw = [F(v,8*len(shifts)) for v in fwht(hist)]
        beta = [1-F(sum(a),4) for a in tabs]
        for center,v in enumerate(raw):
            # Sum squares over the orthonormal basis {1, psi_j}.
            energy = v*v + sum((raw[center^(1<<j)]-mu*v)**2/(1-mu**2)
                               for j,mu in enumerate(beta))
            assert energy**2 <= eta
            positive += energy > 0
            cases += 1
        assert raw[-1] != 0 or any(raw[-1-(1<<j)] != 0 for j in range(b))
    print(f"Radius one: {cases} optimized corrections with {positive} positive energies.")


def window(word, law, t, price):
    """Use products instead of logs for both sides of the crossing."""
    b = len(word)
    B = 1+price
    k = max(0,b-t-(t//price))
    assert 0 <= k <= b-t and (b-k)*price <= t*B
    prob = [price*law[j][x]/B if x else 1/B for j,x in enumerate(word)]
    full = prod(prob)
    assert full*B**b >= 1
    if not k:
        return (0,())
    intervals = [tuple((a+j)%b for j in range(k)) for a in range(b)]
    masses = [prod(prob[j] for j in u) for u in intervals]
    a = next(a for a in range(b)
             if masses[a]**b >= full**k >= masses[(a+1)%b]**b)
    keep = [j for j in range(b) if j not in intervals[a] and j != (a+k)%b]
    assert masses[a]*B**k >= 1
    assert prod(prob[j] for j in keep)*B**(b-k) >= 1
    return (a,tuple(word[j] for j in intervals[a]))


def distance(x,y):
    return sum(a!=b for a,b in zip(x,y))


def weighted_words():
    rng = Random(42)
    pairs = count = 0
    for t,b in [(2,5),(3,7),(4,10),(5,12),(6,14)]:
        for rep in range(10):
            # A nonlinear code with zero. Include a most likely word.
            laws = []
            for j in range(b):
                a = [rng.randrange(1,21) for _ in range(4)]
                if rep%2:
                    a = [1,2**(j+4),3**14,2**(68+j)]
                rng.shuffle(a)
                laws.append([F(1)]+[F(x,sum(a)) for x in a])
            peak = tuple(max(range(1,5),key=law.__getitem__) for law in laws)
            code = [(0,)*b,peak]
            for _ in range(150):
                w = tuple(rng.randrange(5) for j in range(b))
                if all(distance(w,v)>t for v in code):
                    code.append(w)
            def support(w):
                return tuple(bool(x) for x in w)
            def rare(w):
                return sum(laws[j][x] <= F(1,2) for j,x in enumerate(w) if x)
            summary = {w:(support(w), rare(w)) for w in code}
            for x,y in combinations(code,2):
                assert distance(x,y)>t
                sx,rx = summary[x]
                sy,ry = summary[y]
                assert distance(sx,sy) >= t+1-rx-ry
                pairs += 1
            buckets = Counter()
            for w in code[1:]:
                s = sum(support(w))
                prob = prod(laws[j][x] for j,x in enumerate(w))
                # Find a rational upper price, without taking any roots.
                price = F(1)
                while prob*price**s < 1:
                    price *= 2
                key = window(w,laws,t,price)
                buckets[price,key] += 1
                count += 1
            assert max(buckets.values()) <= 7*(t+1)
    # A nonempty common window realized by fifteen different words.
    b,t = 31,15
    code = [tuple((a&j).bit_count()%2 for j in range(1,32)) for a in range(0,32,2)]
    assert all(distance(x,y)==t+1 for x,y in combinations(code,2))
    hits = Counter(window(w,[[F(1),F(1)]]*b,t,F(1)) for w in code[1:])
    assert hits == {(0,(0,)):15}
    for den in range(1,30):
        for num in range(den,5*den):
            q = F(num,den)
            # Check (Q-1) ln(1+1/Q) <= 0.7 ln Q exactly.
            assert (1+1/q)**(10*(num-den)) <= q**(7*den)
    print(f"Weighted words: {count:,} windows, {pairs:,} distance checks "
          "and a tied class of size 15.")


def change_of_measure():
    # Use unnormalized centered monomials to keep the arithmetic rational.
    rng = Random(50)
    b = 6
    points = list(product((1,-1),repeat=b))
    all_bits = (1<<b)-1
    tests = 0
    for m in (0,1,2):
        for rep in range(6):
            means = [F(rng.randrange(-7,8),8) for j in range(b)]
            terms = [(s,rng.randrange(-3,4)) for s in range(1<<b)
                     if b-s.bit_count()<=m]
            density, vals = [], []
            for z in points:
                density.append(prod(1+v*mu for v,mu in zip(z,means)))
                vals.append(prod(z)*sum(c*prod(v-means[j] for j,v in enumerate(z)
                                             if s>>j&1) for s,c in terms))
            Q = [p*v for p,v in zip(density,vals)]
            # The signs in points enumerate the cube in high-bit-first order.
            assert all(y==0 or i.bit_count()<=m for i,y in enumerate(fwht(Q)))
            assert sum(v*v for v in Q)*(1<<b) <= 9**m*sum(map(abs,Q))**2
            norm2 = sum(p*v*v for p,v in zip(density,vals))
            degree_sum = F(0)
            for j,mu in enumerate(means):
                bit = 1<<(b-1-j)
                for i,(p,v) in enumerate(zip(density,vals)):
                    mean = ((1+mu)*vals[i&~bit]+(1-mu)*vals[i|bit])/2
                    degree_sum += p*(v-mean)**2
            assert degree_sum <= 2*(m+sum(x*x for x in means))*norm2
            tests += 1
    print(f"Biased basis: {tests} changes of measure and degree bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    opposite_corners()
    full_ball()
    trace_check()
    fourier_tests()
    lp_test()
    weighted_words()
    change_of_measure()
    affine_example()
