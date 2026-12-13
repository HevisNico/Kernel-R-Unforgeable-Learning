"""Compare the two certificates with exhaustive truth tables on small cubes."""
from collections import Counter
from itertools import combinations
from random import Random
from parity import Family, combine, dot


def exhaustive():
    f = Family(1, 1)
    paths = {f.top ^ combine(f.basis, c) for c in range(1 << len(f.basis))}
    blockers = [b for b in range(1 << f.n) if f.verify_dual(f.all, b)]
    counts = Counter()
    for bans in range(1 << f.n):
        label, w = f.solve(bans)
        path_exists = any(p & bans == 0 for p in paths)
        assert path_exists == (label == 'path')
        if path_exists:
            assert w in paths and w & bans == 0
        else:
            assert w in blockers and w & ~bans == 0
        counts[label] += 1
    assert all(dot(p, q) for p in paths for q in blockers)
    print('16 points:', len(paths), 'paths,', len(blockers), 'blockers,', sorted(counts.items()))
    # Test evaluation independence at the first possible failure boundary.
    masks = [combine(f.noise, c) for c in range(1 << len(f.noise))]
    for k in range(1, 4):
        for indices in combinations(range(f.n), k):
            s = sum(1 << i for i in indices)
            assert len({w & s for w in masks}) == 1 << k
    assert len({w & 15 for w in masks}) == 8
    print('All sets of at most three points are independent. A four-point face is dependent.')


def larger():
    rng = Random(31)
    for d, m, trials in [(1, 2, 128), (2, 1, 96)]:
        f = Family(d, m)
        smaller = 0
        for _ in range(trials):
            p, q = [f.product(i, [rng.getrandbits(len(f.noise)) for _ in range(m)])
                    for i in (0, 1)]
            assert f.verify_dual(f.all, q)
            assert dot(p, q) == 1
            # A generated path need not be the only one inside its support.
            coef = [((p ^ f.top) >> i) & 1 for i in range(f.n)]
            for j in range(f.dim):
                for i in range(f.n):
                    if i >> j & 1:
                        coef[i] ^= coef[i ^ (1 << j)]
            assert all(i.bit_count() < f.half for i, v in enumerate(coef) if v)
            kind, actual = f.solve(f.all ^ p)
            assert kind == 'path' and actual & ~p == 0
            smaller += actual != p
            assert f.solve(q)[0] == 'blocker'
            assert f.solve(q | rng.getrandbits(f.n))[0] == 'blocker'
        print(f'd={d}, m={m}, N={f.n}:', trials, 'pairs and extensions,', smaller, 'strictly smaller paths.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    exhaustive()
    larger()
