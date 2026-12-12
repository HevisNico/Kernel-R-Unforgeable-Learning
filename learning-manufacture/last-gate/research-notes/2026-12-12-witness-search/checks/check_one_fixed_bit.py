"""Finite checks for the fixed-bit construction. Python 3.10+, no packages."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

assert __debug__
G = [p for p in permutations(range(5)) if
     sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0]
one = G[0]
A, B = (1, 2, 0, 3, 4), (1, 0, 3, 2, 4)
c, d = (2, 0, 3, 4, 1), (1, 2, 3, 4, 0)
assert len(G) == 60 and {A, B, c, d} <= set(G)

def mul(x, y):
    return tuple(x[i] for i in y)

def inv(x):
    return tuple(x.index(i) for i in range(5))

def conj(h, x):
    return mul(mul(h, x), inv(h))

def power(x, n):
    v = one
    for _ in range(n):
        v = mul(v, x)
    return v

def bit(x):
    return int(x[0] < x[1])

codes = [tuple(bit(conj(h, x)) for h in G) for x in G]
dist = Counter(sum(a != b for a, b in zip(x, y))
               for x, y in combinations(codes, 2))
assert len(set(codes)) == 60 and sum(map(bit, G)) == 30
assert min(dist) == 18 and dist[18] == 10 and sum(dist.values()) == 1770

def tree(words, depth):
    if len(words) <= 1:
        return True
    if len(words) > 2**depth:
        return False
    for i in range(60):
        p = [w for w in words if w[i]]
        q = [w for w in words if not w[i]]
        if max(len(p), len(q)) <= 2**(depth-1):
            if tree(p, depth-1) and tree(q, depth-1):
                return True
    return False

assert tree(codes, 6) and not tree(codes, 5)
print('Conjugation:', len(set(codes)), min(dist), dist[18], 'depth 6')
assert all(power(u, 30) == one for u in G)
assert [u for u in G if conj(u, A) == A and conj(u, B) == B] == [one]
assert bit(one) == 1 and bit(c) == 0
AB, BA = mul(A, B), mul(B, A)
for sign, x in product((0, 1), repeat=2):
    actual = mul(AB if sign else BA, one if x else c)
    assert (actual in {AB, mul(BA, c)}) == (sign == x)
for x, y in product((0, 1), repeat=2):
    X, Y, Z = (one if x else c), (one if y else c), (one if y else d)
    assert (mul(X, Y) == c) == (x != y)
    assert (mul(X, Z) in {one, mul(c, d)}) == (x == y)
for i, j in product(range(4), repeat=2):
    assert (mul(power(c, i), power(d, j)) == one) == (i == j == 0)
for k in range(1, 4):
    for xs in product((0, 1), repeat=k):
        assert (power(c, k-sum(xs)) != power(c, k)) == any(xs)
print('Calibration, switch, clauses and monomials: OK')

# Balanced rows, tested in compressed form with multiplicities.
def balanced(f):
    assert sum(f) == 0
    rem, counts, length = list(f), [0]*60, 0
    while max(rem) > 0:
        i, j = rem.index(max(rem)), rem.index(min(rem))
        v = min(rem[i], -rem[j])
        D = [k for k in range(60) if k not in (i, j)][:29]
        for table in (set(D+[i]), set(range(60))-set(D+[j])):
            assert len(table) == 30
            for k in table:
                counts[k] += v
            length += v
        rem[i] -= v
        rem[j] += v
    assert length == sum(map(abs, f))
    assert counts == [length//2+x for x in f]

for k in range(61):
    balanced([60*int(j < k)-k for j in range(60)])

def parameters(n, h):
    b = (n+1)//2
    t = 240*b**(h-1)
    W, L = 8*b*t, n**4*t*t
    r = (b-n**4*t//8) % (n+1)
    assert (L//2+4*t*r) % W == W//2
    return b, t, W, L, r

def codebook(W, t):
    return [-W//2+2*t, W//2-2*t]+[s*4*j*W
            for j in range(1, 30) for s in (1, -1)]

def rounding(n, h, M, bias):
    b, t, W, L, r = parameters(n, h)
    assert M < b**h
    assert 1800*W*M < L and 216000*W < L
    phi, a = codebook(W, t), [1, 1, -2]+[0]*57
    base = L//2+4*t*r
    for j in range(h):
        A0 = 3*t//b**j
        assert A0 % 60 == 0
        C = (A0//60*bias+W//2) % W-W//2
        for sign in (-1, 1):
            f = [u+sign*C*v for u, v in zip(phi, a)]
            balanced(f)
            assert all(abs(f[k]-f[l]) >= W for k, l in
                       combinations(range(60), 2) if (k, l) != (0, 1))
            for E in (0, M):
                raw = [base+u+sign*(A0*E-A0//60*bias) for u in f]
                assert all(0 <= z-4*t*r <= L for z in raw)
                if E == 0:
                    assert raw[0]//W == raw[1]//W
                    assert [z % W for z in raw[:2]] == [2*t, W-2*t]
        for E in {b**j, b**(j+1)-1}:
            assert 4*t < 2*A0*E < W-4*t
    assert len({(2*i-59)+60*(2*j-59) for i, j in
                product(range(60), repeat=2)}) == 3600

rng = Random(2471)
for h in (1, 6):
    n = 10001
    M = ((n+1)//2)**h-1
    for bias in [0, -60*M, 60*M]+[rng.randint(-60*M, 60*M) for _ in range(10)]:
        rounding(n, h, M, bias)

# All offsets for a small quotient model. It tests the rounding lemma alone.
cases = 0
for h in (1, 2, 3):
    n = 19
    b, t, W, L, r = parameters(n, h)
    for E in range(1, b**h):
        j = max(j for j in range(h) if b**j <= E)
        v = (3*t//b**j)*E
        for r0 in range(n+1):
            R = L//2+4*t*r0
            pairs = [tuple((R+u+s*v)//W for s in (-1, 1))
                     for u in codebook(W, t)[:2]]
            assert pairs[0] != pairs[1]
            cases += 1
print('Balanced tables and paired offsets:', cases, 'offset cases')

# Enumerate the Boolean port constraints of a two-variable example.
for desired, pin in product((0, 1), repeat=2):
    good = []
    for x, nx, y, ny in product((one, c), repeat=4):
        tests = (mul(x, nx) == c, mul(y, ny) == c,
                 mul(x, y) != power(c, 2),
                 mul(AB if desired else BA, x) in {AB, mul(BA, c)},
                 not pin or y == c)
        if all(tests):
            good.append((bit(x), bit(y)))
    assert sorted(good) == [(x, y) for x, y in product((0, 1), repeat=2)
                    if x == desired and (x or y) and (not pin or not y)]
print('Toy solution counts (0, 1, 2 possible): OK')

# The triangular Hankel application, including the unique parity slack.
trials = 0
for m in range(2, 5):
    for inp in product((0, 1), repeat=3*m-1):
        x, y = inp[:m], inp[m:]
        U = sum(x[i]*x[j]*y[i+j] for i in range(m) for j in range(i))
        pairs = [(o, K) for o in (0, 1) for K in range(2**((m*m).bit_length()))
                 if (U-o-2*K)**2 == 0]
        assert pairs == [(U % 2, U//2)]
        trials += 1
print('Hankel inputs:', trials)

from math import e, log, sqrt
right = [tuple(bit(mul(x, inv(a))) for a in G) for x in G]
dmin = min(sum(p != q for p, q in zip(u, v)) for u, v in combinations(right, 2))
margin = .71*log(60)-log(1.02*1.07*sqrt(80*e))-.01-.1*log(2)
assert dmin == 12 and margin > .049
print('Right translations:', dmin, 'counting margin:', round(margin, 8))

# A compressed full example at k=300. Program p pins x, x OR y must hold,
# and the optional second unit clause forces y to be false.
def integration():
    n, k = 2001, 300
    b0, t, W, L, r = parameters(n, 1)
    J, K = list(range(7, 306)), list(range(306, 605))
    anchors = [0]+J+K
    data = [1, 2, 3, 4]   # x, not x, y, not y
    marks = [5, 6]
    assert len(set(anchors+data+marks)) == len(anchors+data+marks)
    rank = {u:i for i,u in enumerate([one,c]+[v for v in G if v not in (one,c)])}
    phi, alpha = codebook(W, t), [1, 1, -2]+[0]*57
    H = 3*t//60
    def prod(indices):
        v = one
        for i in indices:
            v = mul(v, z[i])
        return v
    def row(*ids):
        return prod(list(ids)+J[:k-len(ids)])
    def raw():
        t0, t1 = prod(J), prod(K)
        U = {i:mul(z[i], t0) for i in range(n) if i not in J}
        V = {i:mul(z[i], t1) for i in [0]+J}
        return U, V
    def cost(p, pin, U, V):
        tests = [(U[i] != one,59) for i in [0]+K]
        tests += [(V[i] != one,59) for i in [0]+J]
        for i,m in zip(marks,(A,B)):
            tests += [(U[i] != m,59),(row(0,i) != m,59)]
        tests += [(U[i] not in (one,c),58) for i in data]
        tests += [(row(i,i+1) != c,59) for i in (1,3)]
        tests += [(row(1,3) == power(c,2),1)]
        switch = row(5,6,1) if p else row(6,5,1)
        tests += [(switch not in {AB,mul(BA,c)},58)]
        if pin:
            tests += [(U[3] != c,59)]
        assert len(tests) < b0
        return sum(a for a,s in tests), sum(s for a,s in tests)
    def observe(U, V, E, D0, off):
        base = L//2+4*t*off
        C = (H*D0+W//2) % W-W//2
        Z = 60*E-D0
        def hidden(u):
            i = rank[u]
            return [(base+phi[i]+s*(C*alpha[i]+H*Z)) for s in (-1,1)]
        lines = [base+W*Z]+[v for i in data for v in hidden(U[i])]
        vals = [2*rank[v]-59 for i,v in U.items() if i not in data]
        vals += [2*rank[v]-59 for v in V.values()]
        packed = [vals[i]+60*vals[i+1] for i in range(0,len(vals)-1,2)]
        if len(vals)%2:
            packed.append(vals[-1])
        lines += [base+W*v for v in packed]
        assert len(lines) <= n
        lines += [base]*(n-len(lines))
        assert all(0 <= v-4*t*off <= L for v in lines)
        return tuple(v//W for v in lines), all(t <= v%W < W-t for v in lines)
    counts = []
    for pin in (0,1):
        for p in (0,1):
            hits = 0
            for values in product((one,c), repeat=4):
                z = [one]+list(values)+[A,B]+[one]*(n-7)
                U,V = raw()
                E,D0 = cost(p,pin,U,V)
                target, active = observe(U | {i:one for i in data},
                                         V,0,D0,r)
                y, ok = observe(U,V,E,D0,r)
                assert active and ((y == target) == (E == 0))
                if y == target:
                    assert ok and bit(mul(z[1],inv(z[0]))) == p
                    hits += 1
            counts.append(hits)
    assert counts == [1,2,0,1]
    for trial in range(20):
        z = rng.choices(G,k=n)
        U,V = raw()
        E,D0 = cost(trial%2,0,U,V)
        off = rng.randrange(n+1)
        y,_ = observe(U,V,E,D0,off)
        base = L//2+4*t*off
        E1 = (y[0]-base//W+D0)//60
        assert E1 == E > 0
        C = (H*D0+W//2) % W-W//2
        for j,i in enumerate(data):
            def pair(u):
                f = rank[u]
                return tuple((base+phi[f]+s*(C*alpha[f]+H*(60*E1-D0)))//W
                             for s in (-1,1))
            assert [v for v in G if pair(v) == y[1+2*j:3+2*j]] == [U[i]]
        assert all(mul(T[i],inv(T[0])) == mul(z[i],inv(z[0]))
                   for T in (U,V) for i in T)
    print('Full compressed example:', counts, 'and 20 off-format words')

integration()
