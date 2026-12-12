"""Finite tests independent of the breadth-first traversal in latin_search.py."""
from collections import Counter
from itertools import product
from random import Random
from project import reject, joint_reject
from latin_search import solve, verifies, separation

def direct(A):
    """Enumerate both endpoint words and solve for each control independently."""
    n = len(A)
    for y in product((0, 1),repeat=n):
        for z in product((0, 1),repeat=n):
            for row in A:
                if len({p for j,(k,p,q) in enumerate(row) if y[j]^z[k] != q}) == 2:
                    break
            else:
                return True
    return False

def control_search(A):
    """Enumerate controls and use binary elimination on the active equations."""
    n = len(A)
    for x in product((0, 1), repeat=n):
        basis = {}
        for i,row in enumerate(A):
            bad = False
            for j,(k,p,q) in enumerate(row):
                if x[i] == p:
                    continue
                v = (1 << (j+1)) | (1 << (k+n+1)) | q
                while v > 1:
                    b = v.bit_length()
                    if b not in basis:
                        basis[b] = v
                        v = 0
                    else:
                        v ^= basis[b]
                if v == 1:
                    bad = True
                    break
            if bad:
                break
        else:
            return True
    return False

def array(n, both):
    return [[((i+j)%n, *both[i*n+j]) for j in range(n)] for i in range(n)]

def randomized(n,rng,planted,mode):
    y,z,x = [[rng.randrange(2) for _ in range(n)] for _ in range(3)]
    c,u,v = [rng.sample(range(n), n) for _ in range(3)]
    out = []
    for i in c:
        row = []
        for j in range(n):
            k = v[(i ^ u[j]) if mode == 2 else ((i+u[j])%n)]
            p = rng.randrange(2) if mode == 0 else int(j<n//2)
            q = y[j]^z[k] if planted and x[len(out)] != p else rng.randrange(2)
            row.append((k,p,q))
        out.append(row)
    return out

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases = Counter()
    paths = Counter()
    def compare(A, oracle):
        stats = Counter()
        out = solve(A,stats)
        assert out is None or verifies(A,out)
        expected = oracle(A)
        assert (out is not None) == expected
        if joint_reject(A):
            assert not expected
            paths["joint_rejects"] += 1
        if reject(A):
            assert not expected
            paths["projection_rejects"] += 1
        raw = solve(A,screen=False)
        assert (raw is not None) == expected and (raw is None or verifies(A,raw))
        cases["YES" if expected else "NO"] += 1
        cases["positive separation" if separation(A) else "zero separation"] += 1
        for key in ["fallback","single","conflicts","mixed","pin","pruned","closed"]:
            paths[key] += int(stats[key] > 0)

    for n in (1,2):
        for values in product(tuple(product((0,1),repeat=2)),repeat=n*n):
            compare(array(n,values),direct)
    print("All sign and parity tables on the cyclic layouts of orders 1 and 2:",sum(cases[t] for t in ["YES","NO"]))
    rng=Random(43118)
    for n in range(3,10):
        for t in range(100):
            compare(randomized(n,rng,t%2, t%3 if n in (4,8) else t%2 ^ (t//2)%2),
                    direct if n <= 4 else control_search)
    print("Additional comparisons of orders 3 through 9:",700)
    print("Combined counts:",dict(cases))
    print("Cases visiting each branch:",dict(paths))
    counts = Counter()
    rawcounts = Counter()
    for n in (16,32,64):
        for t in range(8):
            A = randomized(n,rng,True,1+t%2)
            assert not reject(A) and not joint_reject(A)
            result=solve(A,counts)
            assert verifies(A,solve(A,rawcounts,screen=False))
            assert verifies(A,result)
    assert counts["mixed"]>0
    print("Planted arrays of orders 16, 32, 64 with verified returns:",24)
    print("Unscreened larger-run counters:",dict(rawcounts))
    print("Screened larger-run counters:",dict(counts))
    print("Search checks passed.")

if __name__=="__main__":
    main()
