"""Finite checks for the seed bound and control. Python 3.12 and NumPy."""
import math
from itertools import combinations, permutations, product
import numpy as np
rng = np.random.default_rng(20261212)

# Part 1. The geometric waiting-time calculation of the supplied audit.
for n in (1000, 10000, 100000):
    b = math.ceil(n**(6/7))
    s = np.arange(b, n, dtype=float)
    p = (n-s)/n
    for i in range(8):
        p *= (s-i)/(n-1-i)
    print("scan", n, b, format(np.sum(1/p)/n**2, ".7f"))
assert 200*math.e*3**9*9**9 < 10**16
assert 2*10**16*(1e-6)**7 < math.exp(-50)
for r in range(1, 60):
    for L0 in range(1, 9*r+1):
        for v in range(1, L0+1):
            k = L0-v
            if k < r-1 or L0 < 2*v-1:
                continue
            j, g = k-r+1, 2*k+1-L0
            assert 9*r-L0 == 7*r+1-2*j+g
            assert 7*(2*r-k)-(9*r-L0) == 6-5*j-g
print("history exponents: OK")

# Part 2. Verify a fresh 9 by 32 control matrix after every three erasures.
def full_rank(M, p):
    a = (M % p).copy()
    rows, cols = a.shape
    i = 0
    for j in range(cols):
        nz = np.flatnonzero(a[i:,j])
        if not len(nz):
            continue
        k = i+int(nz[0])
        a[[i,k]] = a[[k,i]]
        a[i] = a[i]*pow(int(a[i,j]), -1, p) % p
        a[i+1:] = (a[i+1:]-a[i+1:,j:j+1]*a[i]) % p
        i += 1
        if i == rows:
            return True
    return False

A = rng.integers(60, size=(9,32))
count = 0
for omit in combinations(range(32), 3):
    M = np.delete(A, omit, axis=1)
    for p0 in (2,3,5):
        assert full_rank(M,p0)
        count += 1
print("erasure tests", count)

# Part 3. Actual A5 rows. Every extension uses a known tail of length eight.
G = [a for a in permutations(range(5)) if
     sum(a[i] > a[j] for i,j in combinations(range(5),2)) % 2 == 0]
assert len(G) == 60 and G[0] == tuple(range(5))
mul = np.array([[G.index(tuple(a[i] for i in b)) for b in G] for a in G])
inv = (mul == 0).argmax(axis=1)
def products(z, ids):
    v = 0
    for i in ids:
        v = mul[v,z[:,i]]
    return v

n = 9+9*32
Z = rng.integers(60,size=(1500,n))
labels = rng.integers(60,size=(1500,9))
labels[:750] = 0
u = np.stack([products(Z,range(i,i+9)) for i in range(9,n,9)],axis=1)
Z[:,:9] = (labels+u@A.T)%60
T = (-u@A.T)%60
assert np.array_equal((Z[:,:9]+T)%60,labels)
W = np.zeros_like(Z)
W[:,:9] = (labels-T)%60
for i in range(9,n):
    tail = rng.choice(i,8,replace=False)
    y = products(Z,[i,*tail])
    W[:,i] = mul[y,inv[products(W,tail)]]
assert np.array_equal(Z,W)
print("A5 recoveries", len(W))

# Scalar check. Fix one outside symbol, a uniform untouched sum, and a
# coefficient that is a unit. Compare the tables conditional on the fixed
# outside symbol and on the initial symbol, simultaneously.
cases = 0
for m in (3,4,5):
    units = [a for a in range(m) if math.gcd(a,m) == 1]
    for _ in range(200):
        a,b = int(rng.integers(m)),int(rng.choice(units))
        t1 = np.zeros((m,m,m),int)
        t2 = np.zeros_like(t1)
        for x,z,u0,v0 in product(range(m),repeat=4):
            t = (-a*x-b*(u0+v0))%m
            t1[x,z,t] += 1
            t2[x,z,(t+z)%m] += 1
        assert np.all(t1 == m) and np.array_equal(t1,t2)
        cases += 1
print("scalar controls", cases)

# Part 4. Simulate exactly the useful pair graph, bypassing discarded rows.
# The finite version uses 80 n^2/2^j rows, largest components first, and
# also takes singleton components. It never uses the letter values to plan.
def schedule(n):
    from collections import deque
    b = math.ceil(n**(6/7))
    J = math.ceil(math.log2(math.log2(n)))
    order = list(range(math.ceil(b/2**J)))
    active = set(order)
    seeds, links = list(order), []
    for j in range(J,0,-1):
        s = len(order)
        den = math.prod(n-i for i in range(9))
        p = (n-s)*(n-s-1)*math.prod(s-i for i in range(7))/den
        m = int(rng.binomial(80*n*n//2**j,p))
        out = sorted(set(range(n))-active)
        adj = {v:[] for v in out}
        for a,b1 in zip(rng.integers(len(out),size=m).tolist(),
                        rng.integers(len(out)-1,size=m).tolist()):
            i,k = out[a],out[b1+(b1>=a)]
            adj[i].append(k)
            adj[k].append(i)
        seen = set()
        trees = []
        for v in out:
            if v in seen:
                continue
            seen.add(v)
            Q = deque([v])
            tree = [(v,None)]
            while Q:
                i = Q.popleft()
                for k in adj[i]:
                    if k not in seen:
                        seen.add(k)
                        tree.append((k,i))
                        Q.append(k)
            trees.append(tree)
        goal = math.ceil(b/2**(j-1))
        for tree in sorted(trees,key=len,reverse=True):
            for v,w in tree[:goal-len(order)]:
                if w is None:
                    seeds.append(v)
                else:
                    assert w in active
                    tail = [order[k] for k in rng.choice(s,7,replace=False)]
                    links.append((v,w,tail))
                order.append(v)
                active.add(v)
            if len(order) == goal:
                break
    assert len(order) == len(active) == b
    z = rng.integers(60,size=n)
    zhat = {i:z[i] for i in seeds}
    for v,w,tail in links:
        # Either orientation of the retained first two slots is legal.
        x = xhat = 0
        for u0 in tail:
            x,xhat = mul[x,z[u0]],mul[xhat,zhat[u0]]
        if rng.integers(2):
            y = mul[mul[z[v],z[w]],x]
            zhat[v] = mul[y,inv[mul[zhat[w],xhat]]]
        else:
            y = mul[mul[z[w],z[v]],x]
            zhat[v] = mul[mul[inv[zhat[w]],y],inv[xhat]]
    assert all(zhat[i] == z[i] for i in order)
    print("pair stages",n,b,len(seeds),len(links))

for n0 in (1000,10000,100000):
    schedule(n0)
