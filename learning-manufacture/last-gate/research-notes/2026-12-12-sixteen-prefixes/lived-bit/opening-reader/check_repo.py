"""Reproduce the public opening and the SAT controls of Kernel R."""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from random import Random
import sys

from cnf import solve
from reader import read, Work, repair
from run import dimacs

HERE = Path(__file__).resolve().parent
SIX = HERE.parents[1]
sys.path[:0] = [str(HERE.parent), str(HERE.parent/'two-flows'), str(SIX/'abstentions')]
from check import build, expected, replay
from families import force, shield
from regular_m2 import compile_graph, lessons
from two_flows import network


def small():
    clauses = [tuple(i*s for i, s in enumerate(row, 1) if s)
               for row in product((-1, 0, 1), repeat=3)]
    live, stops = Counter(), Counter()
    for size in range(4):
        for f in combinations(clauses, size):
            for m in (1, 2, 3):
                l, o = build(3, f, m)
                good = expected(3, f, m)
                w = Work()
                b = read(l, 'D', o[0][:2], w)
                assert not good or b in good
                live[len(good)] += 1
                stops[w.stop] += 1
    print('Published small family, no/one/both:', [live[j] for j in range(3)])
    print('Stops:', sorted(stops.items()))
    for v in (0, 1):
        l, o = build(1, [(1 if v else -1,)])
        seq = repair(l, 'D', o[0][:2])
        assert seq[:2] == list(o[v][:2])
        assert set(seq) == set(l) - {'D'} and len(seq) == len(l)-1
        assert replay(l, seq)[0] == replay(l, o[0])[0]
    print('Both original twins repaired and replayed.')


def scrambled(l, opening, seed):
    rng = Random(seed)
    ids = list(l)
    rng.shuffle(ids)
    labels = {key: i for i, key in enumerate(ids)}
    ports = sorted(set().union(*l.values()))
    rng.shuffle(ports)
    names = {p: i for i, p in enumerate(ports)}
    masked = {labels[i]: tuple(names[j] for j in sorted(l[i])) for i in ids}
    return masked, labels['D'], tuple(labels[k] for k in opening)


def flows():
    for value in (0, 1):
        f = [((1 if value else -1),)*3]
        # Satisfying with z=(0,1). The total equations force the unit.
        c, i = network([(0, 1)], f, [value], [0, 1], ([3], [2]), (4, 3))
        assert c.valid()
        l, o = build(len(c.val)-1, c.cnf, i)
        w = Work()
        b = read(l, 'D', o[0][:2], w)
        assert b == value and len(set().union(*l.values())) == 10851
        print('Two flows, 10851 ports, bit', b, w.stop, 'learned', w.learned)
        g = compile_graph(1, f, 1)
        raw = dict(enumerate(lessons(g)))
        assert read(raw, len(raw)-1, g[-1][0][::-1]) == value
    print('Both regular three-port controls passed.')
    for target in range(16):
        clauses = shield(force(target))
        n = max(abs(x) for c in clauses for x in c)
        for j in range(4):
            l, o = build(n, clauses, j+1)
            assert read(l, 'D', o[0][:2]) == (target >> j) & 1
    print('Padded triples (612 clauses): 64/64 marks from public supports.')


def full_sat():
    for name in ('projective31.cnf', 'abstentions/random80.cnf'):
        n, f = dimacs((SIX/name).read_text())
        for physical in (False, True):
            stats = []
            word = solve(f, n, stats, openings=physical)
            assert len(word) == n
            assert all(any(word[abs(x)-1] == (x > 0) for x in c) for c in f)
            print(Path(name).name, 'M2' if physical else 'CNF', 'calls', len(stats),
                  'learned (first / total)', stats[0].learned, sum(w.learned for w in stats))
            print('Checked word', ''.join(map(str, word)))
        if n == 80:
            assert word[:4] == (1, 1, 1, 0)
            l, o = build(n, f)
            for seed in (42, 73, 109):
                w = Work()
                assert read(*scrambled(l, o[0][:2], seed), w) == 1
                print('Anonymous random80, seed', seed, w.stop, 'learned', w.learned)
    rng = Random(66)
    sat = 0
    for _ in range(64):
        n = rng.randint(2, 7)
        f = [tuple(rng.choice((-1, 1))*rng.randint(1, n)
                   for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(1, 18))]
        word = solve(f, n, openings=True)
        assert bool(expected(n, f, 1)) == (word is not None)
        sat += word is not None
    print('Physical SAT self-reduction, 64 small truth tables. SAT:', sat, 'UNSAT:', 64-sat)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    small()
    flows()
    full_sat()
