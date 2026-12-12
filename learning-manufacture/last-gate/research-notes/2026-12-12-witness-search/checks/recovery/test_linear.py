"""Reproduce the linear example and audit exact branch decisions."""
from collections import Counter
from itertools import combinations
import json
from random import Random
from block_projection import fast_decide, decide, biconnected
from linear_guards import degree_four_ring, dense_ring, base, check_shape, linear_wrap, make_guard
from public_recovery import solve
from test_public import scramble, check_trace
import upstream63 as ref


def audit():
    rng = Random(53)
    for i in range(600):
        n = rng.randint(3,9)
        rows=[tuple(t*rng.choice((-1,1)) for t in rng.sample(range(1,n+1),rng.randint(1,3)))
              for j in range(rng.randint(1,40))]
        t = rng.choice(rng.choice(rows))
        for pin in (t,-t):
            exact=any((bool(s & (1<<(abs(pin)-1)))==(pin>0)) and all(
                any(bool(s & (1<<(abs(l)-1)))==(l>0) for l in c) for c in rows)
                      for s in range(1<<n))
            assert fast_decide(rows,pin,4096)[0] == exact == decide(rows,pin,4096)[0]
            assert fast_decide(rows,pin,0)[0] is None
    print('1,200 pinned formulas matched exhaustive truth tables and a second DPLL.')


def main():
    audit()
    g=make_guard(0)
    check_shape(g)
    assert len(g)==651 and all(max(c)>0 for c in g)
    assert fast_decide(g,-1,3000)[0] is False and decide(g,-1,3000)[0] is False
    print('63-variable guard, 651 clauses. All ones satisfy. Pin -1 refuted by two solvers.')
    for target, seed in ((15,None),(15,6443),(0,8745),(9,9021)):
        cs=linear_wrap(base(target),g)
        if seed:
            cs=scramble(cs,seed)
        assert len(cs)==31312
        if seed is None:
            pairs=[p for c in cs for p in combinations(sorted(map(abs,c)),2)]
            assert len(pairs)==len(set(pairs))
            counts=Counter(l for c in cs for l in c)
            assert all(-t in counts for t in counts if abs(t)>4)
            assert not ref.affine_from_cnf(cs) and not ref.probe_guards(cs)
            assert len(ref.simplify_with_forces(cs,set())) ==len(cs)
            assert ref.from_cnf(cs,43)['candidates']==list(range(16))
            print('PR 63 scan, probing and simplification: no cut, no pin, no deletion.')
        assert solve(cs,'pairs')['candidates']==list(range(16))
        ans=solve(cs)
        assert ans['separator_stats']['refutations']==48 and ans['restored_centers']==16
        check_trace(ans,target)
        print('target', target,'seed', seed, json.dumps(ans,sort_keys=True))


    cs=scramble(dense_ring(linear_wrap(base(15),g)),1034)
    assert len(cs)==55936 and len(biconnected(cs))==1
    pairs=[p for c in cs for p in combinations(sorted(map(abs,c)),2)]
    assert len(pairs)==len(set(pairs))
    counts=Counter(l for c in cs for l in c)
    assert all(-t in counts and counts[t]+counts[-t]>=3 for t in counts)
    assert solve(cs,'leaves')['candidates']==list(range(16))
    ans=solve(cs)
    check_trace(ans,15)
    assert ans['separator_stats']['free_pieces']==3078
    print('55,936 clauses, one biconnected block. Leaf test inconclusive. Two-variable boundary:',json.dumps(ans,sort_keys=True))


    cs=degree_four_ring(linear_wrap(base(15),g))
    assert len(cs)==92872 and len(biconnected(cs))==1
    pairs=[p for c in cs for p in combinations(sorted(map(abs,c)),2)]
    assert len(pairs)==len(set(pairs))
    counts=Counter(l for c in cs for l in c)
    assert all(-t in counts and counts[t]+counts[-t]>=4 for t in counts)
    assert all(any(v>3078 for v in c) for c in cs[31312:])
    ans=solve(cs)
    assert ans['candidates']==list(range(16)) and ans['delete_one'] is None
    print('92,872 clauses, minimum occurrence four, unique live index 15. Combined method:',ans['status'])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
