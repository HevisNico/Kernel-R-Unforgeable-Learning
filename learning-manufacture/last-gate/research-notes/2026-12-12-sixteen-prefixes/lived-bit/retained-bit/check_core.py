"""Finite controls independent of the lower-bound argument."""
from dataclasses import replace
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random

import shortage as s
from banks import family
from check_physical import build, published
from check import expected
from run import dimacs
from interface import check as check_interface


def graphs():
    total = failures = 0
    for m in range(1, 5):
        n = 4
        assignments = list(permutations(range(n), m))
        for mask in range(1 << (m*n)):
            rows = [tuple(j for j in range(n) if mask >> (n*i+j) & 1) for i in range(m)]
            choice, cut = s.matching(rows)
            direct = any(all(t[i] in rows[i] for i in range(m)) for t in assignments)
            assert direct == (choice is not None)
            if choice is None:
                assert len({j for i in cut for j in rows[i]}) < len(cut)
                failures += 1
            else:
                assert len(set(choice)) == m
                assert all(choice[i] in rows[i] for i in range(m))
            total += 1
    print('Bipartite graphs', total, 'verified deficient sets', failures)


def formulas():
    rng = Random(6612)
    triggered = checked = tagged = 0
    for trial in range(1250):
        n = rng.randint(2, 8)
        f = [tuple(rng.choice((1, -1))*rng.randint(1, n)
                   for _ in range(rng.randint(1, 5))) for _ in range(rng.randint(1, 17))]
        if trial % 4 == 0:
            n = 7
            f = [(-1, 2, 3), (-1, 4, 5), (-1, 6, 7)]
            f.extend((-i, -j) for i, j in combinations(range(2, 8), 2)
                     if rng.random() < 0.56)
        if trial % 61 == 0:
            f.append(())
        live = [a for a in product((0, 1), repeat=n)
                if all(any(a[abs(x)-1] == (x > 0) for x in c) for c in f)]
        plain = s.clauses_of(s.guards(f))
        for proof in s.exclusions(plain):
            assert s.verify(plain, proof)
            x = proof.trigger
            assert all(a[abs(x)-1] != (x > 0) for a in live)
            tagged += 1
        for mark in {1, n}:
            trace = []
            got = s.marked(f, mark, trace=trace, relations=True)
            assert not live or got in {a[mark-1] for a in live}
            triggered += bool(trace)
            checked += 1
    # Mutating a capacity proof cannot silently authorize a deletion.
    clauses = s.clauses_of(s.guards(family(1)))
    p = s.exclusions(clauses)[0]
    assert not s.verify(clauses, replace(p, trigger=-p.trigger))
    a, b, indices, classes = p.cuts[0]
    assert not s.verify(clauses, replace(p, cuts=((a,b,indices,classes[:-1]),)))
    print('CNF truth tables', checked, 'with exclusions after projection', triggered,
          'raw exclusions verified', tagged, 'bad proofs rejected', 2)


def records():
    universe = [tuple(i*x for i, x in enumerate(t, 1) if x)
                for t in product((-1, 0, 1), repeat=3)]
    counts = [0, 0, 0]
    for size in range(4):
        for f in combinations(universe, size):
            for m in (1, 2, 3):
                l, o = build(3, f, m)
                good = expected(3, f, m)
                b = s.read(l, 'D', o[0][:2], relations=True)
                assert not good or b in good
                counts[len(good)] += 1
    print('Public M2 choices by number of live bits', counts)
    six = Path(__file__).resolve().parents[2]
    n, f = dimacs((six/'abstentions'/'random80.cnf').read_text())
    l, o = build(n, f)
    w, e = s.Work(), []
    got = s.read(l, 'D', o[0][:2], w, e, relations=True)
    old = s.Work()
    assert published.read(l, 'D', o[0][:2], old) == got == 1
    print('random80 first M2 bit', got, 'exclusions', len(e),
          'old and new learned conflicts', old.learned, w.learned)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    graphs()
    formulas()
    check_interface()
    records()
