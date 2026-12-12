"""One hidden inconsistent cycle per external control word."""
from itertools import product
from collections import Counter
from latin_search import scan, separation, small_conflict, solve


def build(n,d,r):
    if (r < 4 or r%2 or d < 1 or d&(d-1) or n&(n-1)
            or n < d*(1 << (2*r))):
        raise ValueError("use powers of two n,d and an even r>=4 with n/d>=4**r")
    H = 2*d
    ext = [H << i for i in range(r-1)]
    ext.append(sum(ext))
    A = [[(j^i, j%2 if i<H else 0, 0) for j in range(n)] for i in range(n)]
    for block, word in enumerate(product((0,1), repeat=r)):
        start = block*(d << r)
        cur = start
        vertices = []
        for pos,i in enumerate(ext):
            nxt = cur ^ i
            j = nxt if pos%2 else cur
            A[i][j] = (j^i, 1-word[pos], int(pos+1==r))
            vertices.append(cur//H)
            cur = nxt
        assert cur == start and len(set(vertices)) == r
    return A,ext


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n,d,r in [(256,1,4),(512,2,4),(1024,1,4)]:
        A,ext = build(n,d,r)
        assert separation(A) == d
        trial = {i:int(sum(p for _,p,_ in row)*2 >= n) for i,row in enumerate(A)}
        assert all(trial[i]==0 for i in ext)
        walk,_,_ = scan(A,trial,{})
        assert set(ext) <= set(walk)
        for i in ext:
            assert scan(A,{j:x for j,x in trial.items() if j!=i},{})[0] is None
        keys,closed = small_conflict(A,{},{},trial,sorted(set(walk)))
        assert closed and keys == ext
        for word in product((0,1),repeat=r):
            assert scan(A,dict(zip(ext,word)),{})[0] is not None
        partial = {ext[0]:1}
        conflict,free,_ = scan(A,partial,{})
        assert conflict is None and len(free)==n+2**(r-1)
        singles = sum(len(c)==1 for c in free)
        assert singles == 2**r
        # The unmodified procedure pins a pair until m = 2*singles here.
        forced_depth = len(free)-2*singles
        assert d<=8
        stats=Counter()
        assert solve(A,stats) is None and stats["nodes"]==stats["closed"]==1
        print("n=%d d=%d r=%d  raw pin depth >=%d  screened nodes=%d" %
              (n,d,r,forced_depth,stats["nodes"]))
        del A
    print("Every proper subset of the four special shifts admits the trial.")
    print("All 16 assignments on those shifts fail in each array.")
    print("Obstruction checks passed.")


if __name__=="__main__":
    main()
