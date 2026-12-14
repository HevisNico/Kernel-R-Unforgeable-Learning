"""Finite wiring, field and truth-table controls. No asymptotic girth claim for these graphs."""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

from linear_choice import equal_pair, exclusions
from tables import Recording, compile_formula, lift, signed_matrix, wire
from check_deletion import check_shape, covers, recordings

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'opening-reader'))
from three_pins import hybrid
from ports import project
from reader import public_rows
from check import replay


def small():
    counts = Counter()
    for n in range(1, 6):
        for rec in recordings(n):
            covers_here = covers(rec)
            used = set().union(*covers_here)
            counts['records'] += 1
            for p in (2, 3, 5, 7):
                blocked = set(exclusions(rec, p))
                assert blocked <= set(rec.blocked) and blocked.isdisjoint(used)
                pair = equal_pair(rec, p)
                assert pair is None or pair in blocked
                counts[p] += len(blocked)
    print('Independent cover enumeration on', counts['records'], 'references')
    print('Excluded blocked supports, fields 2 / 3 / 5 / 7', *(counts[p] for p in (2, 3, 5, 7)))


def control_matrix(p):
    # A small incidence table, deliberately below the expansion bound.
    matrix = signed_matrix([((i+1) % 7, (i+3) % 7) for i in range(7)], p)
    solutions = [v for v in product(range(p), repeat=7)
                 if all(sum(v[i]*b for i, b in row) % p == 0 for row in matrix)]
    assert solutions == [(0,)*7]
    return matrix


def check_replays(t, rec, blocked, owners, clauses):
    used = set()
    count = 0
    lessons = dict(enumerate(rec.order[:-1]))
    for word in product((0, 1), repeat=3):
        model = {i+1: v for i, v in enumerate(word)}
        for key in t.values:
            if isinstance(key, tuple):
                _, j, pos, *rest = key
                model[key] = 0 if rest else model[abs(clauses[j][pos])]
        good = all(any(word[abs(i)-1] == (i > 0) for i in c) for c in clauses)
        try:
            bits = t.evaluate(model)
        except ValueError:
            assert not good
            continue
        assert good and None not in bits
        cover = lift(bits, blocked, owners)
        assert rec.last not in cover and cover <= set(rec.order)
        order = sorted(lessons, key=lambda i: lessons[i] not in cover)
        end, log = replay(lessons, order)
        assert end == rec.ports and {change for _, change in log if change} == cover
        used.update(cover)
        count += 1
    return used, count


def openings(rec):
    lessons = dict(enumerate(rec.order))
    seen = {}
    count = 0
    blocked = set(rec.blocked)
    for i, lesson in lessons.items():
        if lesson not in blocked:
            continue
        for port in lesson:
            if port in seen:
                j = seen[port]
                for order in ((i, j), (j, i)):
                    args = lessons, len(lessons)-1, order
                    assert project(*public_rows(*args), keep_ids=True) is None
                    assert hybrid(*args) is None
                    count += 1
            seen[port] = i
    return count


def controls(p):
    matrix = control_matrix(p)
    clauses = [(1, 2, 3)]
    t = compile_formula(3, clauses, matrix, p)
    rec, blocked, owners = wire(t)
    check_shape(rec, writer_pairs=True)
    used, count = check_replays(t, rec, blocked, owners, clauses)
    assert count == 7
    if p == 3:
        assert openings(rec) == 2*len(t.gates)
        print('Unrecognized projections and hybrid abstentions on all ordered conflicts', 2*len(t.gates))
    totals = []
    for q in (2, 3, 5, 7):
        found = set(exclusions(rec, q))
        assert found <= set(rec.blocked) and found.isdisjoint(used)
        assert bool(found) == (p == q)
        pair = equal_pair(rec, q)
        assert (pair is not None) == (p == q == 3)
        assert pair is None or pair in found
        totals.append(len(found))
    print('One clause, field', p, 'ports', len(rec.ports), 'blocked', len(rec.blocked),
          'exclusions with 2 / 3 / 5 / 7', *totals)


def zero_or_one():
    matrix = control_matrix(3)
    all_clauses = [tuple(s*i for i, s in enumerate(signs, 1))
                   for signs in product((-1, 1), repeat=3)]
    rng = Random(1347)
    for clauses in (all_clauses[:-1], all_clauses):
        t = compile_formula(3, clauses, matrix)
        rec, blocked, owners = wire(t)
        check_shape(rec, writer_pairs=True)
        used, count = check_replays(t, rec, blocked, owners, clauses)
        assert count == 8 - len(clauses)
        choice = equal_pair(rec)
        assert choice in rec.blocked and choice not in used
        # Independently permute port IDs and the writer and blocked lists.
        ports = sorted(rec.ports)
        rng.shuffle(ports)
        rename = lambda w: frozenset(ports[i] for i in w)
        writers = list(map(rename, rec.writers[:-1]))
        stalls = list(map(rename, rec.blocked))
        rng.shuffle(writers)
        rng.shuffle(stalls)
        other = Recording([*writers, *stalls, rename(rec.last)])
        choice = equal_pair(other)
        assert choice in other.blocked and choice not in set(map(rename, used))
        print('Clauses', len(clauses), 'ports', len(rec.ports), 'lifted repairs', count,
              'public equal-pair check passed in both orders')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    small()
    controls(3)
    controls(5)
    zero_or_one()
