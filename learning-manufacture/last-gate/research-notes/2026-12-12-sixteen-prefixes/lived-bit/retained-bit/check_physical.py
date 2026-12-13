"""Public M2 reads, successful replays and translation through both PR 66 splits."""
import argparse
from pathlib import Path
from random import Random
import sys

import shortage
from banks import compile_three, family, sizes, witness
import reader as published

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parent/'safe-deletion')]
from check import build, replay
from safe_deletion import Recording, split_blocked, split_writers


def confirm(lessons, orders, triples, word, bit):
    """Build the repaired writer set separately from the reader and replay it."""
    assert word[1] == bit
    chosen = {f'A{bit}', f'N{bit}', ('T' if bit else 'F') + 'read'}
    chosen.update(f'L{i}' for i in range(len(triples)+2))
    for j, clause in enumerate(triples):
        valid = [i for i, x in enumerate(clause) if word[abs(x)] == (x > 0)]
        assert valid
        pos = valid[0]
        chosen.add(('B' if pos else 'H') + str(j))
        chosen.add(f'Q{j}.{pos}')
        for i, x in enumerate(clause):
            v = word[abs(x)]
            slot = f'{j}.{i}'
            chosen.add(('T' if v else 'F') + slot)
            if i != pos:
                chosen.update(('Z' + slot, f'P{v}.' + slot))
    first = orders[bit][:2]
    sequence = first + tuple(sorted(chosen - set(first))) + tuple(
        sorted(lessons.keys() - chosen - set(first) - {'D'}))
    assert len(sequence) == len(lessons)-1 and set(sequence) == lessons.keys()-{'D'}
    full, log = replay(lessons, sequence)
    assert full == frozenset().union(*lessons.values())
    assert {name for name, change in log if change} == chosen
    return chosen


def transfers(lessons, orders, chosen):
    ids = {p: i for i, p in enumerate(sorted(set().union(*lessons.values())))}
    table = {i: frozenset(ids[x] for x in row) for i, row in lessons.items()}
    for sequence in orders:
        full, log = replay(lessons, sequence)
        assert full == set(ids) and log[-1] == ('D', {'d'})
        early = [i for i, changed in log if changed and i != 'D']
        later = [i for i, changed in log if not changed and i not in ('N0', 'N1')]
        order = early + ['N0', 'N1'] + later + ['D']
        base = Recording([table[i] for i in order])
        assert base.conflict() == (table['N0'], table['N1'])
        copy, project = split_blocked(base)
        final, control = split_writers(copy)
        for record in (base, copy, final):
            pair = record.conflict()
            assert pair
            w, audit = published.Work(), []
            b = shortage.read({x: x for x in record.order}, record.last, pair, w, audit)
            assert audit and w.stop == 'forced' and not w.visits
            drop = pair[1-b]
            if record is final:
                drop = control[drop]
            if record is not base:
                drop = project[drop]
            assert drop in base.conflict() and drop not in {table[x] for x in chosen}
            surviving = base.without(drop)
            assert {table[x] for x in chosen} <= set(surviving.order[:-1])
            yield len(record.order)


def shuffle(lessons, opening, seed):
    rng = Random(seed)
    keys = list(lessons)
    rng.shuffle(keys)
    index = {x: i for i, x in enumerate(keys)}
    ports = sorted(set().union(*lessons.values()))
    rng.shuffle(ports)
    names = {x: i for i, x in enumerate(ports)}
    public = {index[x]: tuple(names[p] for p in sorted(lessons[x])) for x in keys}
    return public, index['D'], tuple(index[x] for x in opening)


def one(k, d, answer, baseline=False, compare=False):
    f = family(k, d, answer)
    n, triples, recipe = compile_three(f)
    lessons, orders = build(n, triples)
    public = lessons, 'D', orders[0][:2]
    old = None
    if baseline:
        old = published.Work()
        assert published.read(*public, old) == answer
        assert old.stop == 'learned bit' and old.learned >= d**k
        assert old.projected == len(recipe) and old.guards == len(f)
        assert old.folds == 2 and not old.joins and not old.shared and not old.equations
    w, audit = published.Work(), []
    got = shortage.read(*public, w, audit)
    assert got == answer and w.stop == 'forced' and not w.learned and not w.visits
    assert len(audit) == k*sizes(d)[0]
    assert all(p.method == 'matching' and len(p.rows) == d
               and len(p.cuts[0][-1]) == d-1 for p in audit)
    if k <= 4 or k == 32:
        other = published.Work()
        assert shortage.read(*shuffle(lessons, orders[0][:2], 100*k+d), other) == got
        assert not other.visits and other.stop == 'forced'
    # No witness until the two calls have returned.
    chosen = confirm(lessons, orders, triples, witness(n, recipe, d, answer), got)
    ports = len(set().union(*lessons.values()))
    sizes_seen = list(transfers(lessons, orders, chosen)) if compare else []
    print('d', d, 'k', k, 'bit', got, 'ports', ports, 'lessons', len(lessons),
          'old conflicts/decisions', (old.learned, old.visits) if old else 'skipped',
          'checked exclusions', len(audit), 'new decisions', w.visits,
          'replayed', 'translated sizes', sizes_seen, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Enable assertions')
    for k in (1, 2, 3):
        one(k, 3, 1, baseline=True, compare=(k == 1))
    one(2, 3, 0, baseline=True, compare=True)
    one(1, 4, 0, baseline=True, compare=True)
    if args.all:
        one(4, 3, 1, baseline=True, compare=True)
        for bit in (0, 1):
            one(32, 3, bit)
        one(12, 4, 1)


if __name__ == '__main__':
    main()
