"""Reproduce the two PR 63 results. The solver receives only transformed clauses."""
from itertools import product
from random import Random
from collections import Counter
import json
import upstream63 as ref
import public_recovery as solver


def scramble(cs,seed):
    rng = Random(seed)
    used = sorted({abs(k) for c in cs for k in c if abs(k)>4})
    new = list(range(5,5+len(used)))
    rng.shuffle(new)
    code = {k:v*rng.choice([-1,1]) for k,v in zip(used,new)}
    out = []
    for c in cs:
        d = [(1 if v>0 else -1)*code.get(abs(v),abs(v)) for v in c]
        rng.shuffle(d)
        out.append(tuple(d))
    rng.shuffle(out)
    return out


def check_trace(x, j):
    assert x["candidates"] == [j]
    tr = x["trace"]
    assert tr["rank"] == 14 and len(tr["exposed"])==4 and j in tr["exposed"]
    mask = tr["dependence"]
    assert mask and mask >> x["delete_one"] & 1 and not (mask >> j & 1)
    # Row-wise moment check, independent of the solver's column representation.
    vector = 0
    for s in range(16):
        v = (s << 1) | 1
        for position, col in enumerate(tr["gate_tables"], 5):
            v |= ((col >> s) & 1) << position
        if mask & (1 << s):
            for i in range(7):
                if v & 1 << i:
                    vector ^= v << (7*i)
    assert vector == 0


def guard_tests():
    for j in range(16):
        base = [(k if j & (1 << (k-1)) else -k, 5*a, 6*b)
                for k,a,b in product(range(1,5),(-1,1),(-1,1))]
        cs=ref.wrap(base)
        assert len(cs)==5272
        if j==15:
            assert ref.from_cnf(cs,43)['candidates']==list(range(16))
            assert not ref.probe_guards(cs)
            assert len(ref.simplify_with_forces(cs,set())) == 5272
        for example in (cs, scramble(cs, j+193)):
            ans = solver.solve(example)
            check_trace(ans, j)
            assert ans['restored_centers']==16 and ans['fixed_variables']==868
            assert ans['singleton_blocks']['9 vars, 54 clauses']==96
    print("GUARD, 32 runs across 16 indices, with and without renaming and sign flips.")
    print("Last result:",json.dumps(ans,sort_keys=True))


def network_tests():
    for j in range(16):
        m=16
        edges=[(v,v+1) for v in range(m-1)] if j%2==0 else None
        cs=ref.paired_cnf(m,37,41,(j+1)%2,j,seed=835+j,edges=edges)
        ans=solver.solve(scramble(cs, 98312+j),mode="flow")
        check_trace(ans, j)
        assert ans['moduli']==[37,41] and ans['shared']==m
        assert ans["selector_equation"]=={"coefficients":[1,2,4,8],"rhs":j}
    print("16 signed, shuffled trees and cycles: all 16 target indices recovered.")
    rng=Random(187)
    for trial in range(8):
        m=15+trial
        p,q=43,53
        j=rng.randrange(16)
        edges=[(0,v) for v in range(1,m)]
        if trial:
            edges.extend((v,w) for v in range(1,m) for w in range(v+1,m)
                         if rng.randrange(8)<trial//2)
            edges=[(v,w) if rng.getrandbits(1) else (w,v) for v,w in edges]
            rng.shuffle(edges)
        cs=ref.paired_cnf(m,p,q,0,j,seed=421+trial,edges=edges)
        ans=solver.solve(scramble(cs, 189+trial),mode="flow")
        check_trace(ans,j)
        assert ans['moduli']==[p,q] and ans['shared']==m
    print("Eight additional signed graphs including a star, with moduli 43 and 53.")
    for m,p,q,b,j in ((16,37,41,0,0),(16,37,41,1,15),(64,83,89,22,9)):
        cube=[(v,v^(1<<k)) for v in range(m) for k in range(m.bit_length()-1)
              if not v&(1<<k)]
        cs=ref.paired_cnf(m,p,q,b,j,seed=835+j,edges=cube)
        vcount=len({abs(v) for c in cs for v in c})
        ans=solver.solve(scramble(cs,11234+j),mode="flow")
        check_trace(ans,j)
        assert ans['moduli']==[p,q] and ans['shared']==m
        print("Signed shuffled cube",m,vcount,"variables",len(cs),"clauses", json.dumps(ans,sort_keys=True))


def arbitrary_tests():
    rng = Random(31)
    hist=Counter()
    for i in range(400):
        n = rng.randint(4,9)
        cs = []
        for _ in range(rng.randrange(1,38)):
            names = rng.sample(range(1,n+1),rng.choice((1,2,3,3,3,3)))
            cs.append(tuple(k*rng.choice((-1,1)) for k in names))
        actual={x&15 for x in range(1<<n) if all(
            any(bool(x & (1 << (abs(v)-1)))==(v>0) for v in c) for c in cs)}
        for mode in ("auto","flow"):
            ans=solver.solve(cs,mode=mode)
            assert actual <= set(ans["candidates"]) and ans["delete_one"] not in actual
            hist[mode,ans['status']]+=1
    print("400 small CNFs checked against all assignments:",sorted(hist.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    guard_tests()
    arbitrary_tests()
    network_tests()
