"""Reproduce the two families. Run from a checkout with the adjacent experiments."""

from collections import Counter
from itertools import combinations, permutations, product
from unittest.mock import patch

from affine import guards
from pin_family import core, public, recording, repaired, split, ternary
from ports import project
from reader import Work, join_triples, public_rows, read, shared_contexts
from three_pins import (certify, check_steps, consequences, derive, hybrid, occurrences,
                        propagate, verify)
from check import expected, replay
from check_deletion import check_shape
from safe_deletion import Recording


def check_core(k):
    clauses, ones = core(k)
    index = occurrences(clauses)
    assert len(clauses) == 768*k + 185 and len(index) == 2*(172*k + 36)
    assert all(any((abs(i) in ones) == (i > 0) for i in c) for c in clauses)
    assert len({frozenset(map(abs, c)) for c in clauses}) == len(clauses)
    for i in index:
        if i > 0:
            assert len(index[i]) + len(index[-i]) >= 4
            for c, d in product(index[i], index[-i]):
                assert set(map(abs, c)).intersection(map(abs, d)) == {i}
    bad = guards(clauses)
    assert not join_triples(bad) and shared_contexts(bad) == (bad, 0)
    # Every other pair of distinct pins already starts closed.
    pairs = {tuple(sorted((-a, -b))) for c in clauses if len(c) == 3 for a, b in combinations(c, 2)}
    assert all(propagate(index, pins) is not None for pins in pairs)
    proof = derive(clauses)
    assert len(proof) == 13*k and {1, 2} <= consequences(clauses, proof)
    print('Core', k, 'groups, pairs able to start propagation', len(pairs),
          'conflicts 0, local lines', len(proof))


def check_parities():
    # The XOR of all three equations fixes bit 1. Omitting any leaves it free.
    counts = Counter()
    for rhs in product((0, 1, None), repeat=3):
        clauses = []
        for row, y in zip([(1, 2, 3), (2, 4, 5), (3, 4, 5)], rhs):
            if y is not None:
                for bits in product(range(2), repeat=3):
                    if sum(bits) % 2 != y:
                        clauses.append(tuple(-v if b else v for b, v in zip(bits, row)))
        rec, _ = recording(5, clauses, 1)
        possible = expected(5, clauses, 1)
        out = hybrid(*public(rec))
        assert possible == ({0, 1} if out is None else {out})
        counts[out] += 1
    assert counts == {0: 4, 1: 4, None: 19}
    print('Small parity systems, forced 0 / forced 1 / both', counts[0], counts[1], counts[None])


def check_cover(rec, cover):
    lessons, delete, (a, b) = public(rec)
    assert cover.issubset(rec.order) and rec.last not in cover
    assert lessons[a] not in cover and lessons[b] in cover
    # Try the winning pair first. Replay every surviving lesson, including stalls.
    tail = [i for i in lessons if i not in (a, b, delete)]
    order = [b, a] + sorted(tail, key=lambda i: lessons[i] not in cover)
    end, log = replay(lessons, order)
    assert end == rec.ports and {change for _, change in log if change} == cover


def check_public(k, edges, form, rec, cover, size, alternative):
    check_cover(rec, cover)
    if form == 'both':
        check_shape(rec, writer_pairs=True)
        assert len(rec.ports) == 90*size + 53 and len(rec.order) == 92*size + 56
    else:
        assert len(rec.ports) == 20*size + 11 and len(rec.order) == 22*size + 14

    args = public(rec)
    n, rows = public_rows(*args)
    # A different blocked lesson is excluded even without the artificial opening row.
    lessons, delete, (a, b) = args
    order = [b, a] + [i for i in lessons if i not in (a, b, delete)]
    assert alternative in rec.blocked and alternative not in rec.conflict()
    assert any(t != alternative and t & alternative for t in rec.blocked)
    writer = order.index(rec.order.index(alternative)) + 1
    assert check_steps(n, rows[1:], [(-writer,)])
    assert len(project(n, rows)) == size + 4
    answer = certify(*args)
    if edges:
        assert answer is None
        local = 'abstain'
    else:
        bit, proof = answer
        assert bit == 1 and len(proof) == 13*k + 1
        assert Counter(map(len, proof)) == {3: 9*k, 2: 3*k, 1: k + 1}
        assert not verify(n, rows, [proof[-1]])
        assert not verify(n, rows, [(-1,)])
        assert not verify(n, rows, [(n+1,), (1,)])
        local = str(len(proof))
        if k == 2 and form == 'base':
            assert not verify(n, rows, proof[:-1] + [(-1,)])
            rev = (*args[:2], args[2][::-1])
            reverse_bit, reverse_proof = certify(*rev)
            assert reverse_bit == 0 and verify(*public_rows(*rev), reverse_proof)
    assert hybrid(*args) == 1
    w = Work()
    if k == 2:
        assert read(*args, w) == 1
        assert w.learned >= 27**(k-1) and w.guards == 768*k + 185
        work = f'learned {w.learned}, decisions {w.visits}'
    else:
        # Check just the actual preprocessing boundary. Never count a simulated search.
        with patch('reader.lift', return_value=None) as lift:
            assert read(*args, w) is None
            lift.assert_called_once()
            assert len(lift.call_args.args[0]) == 768*k + 185
        work = 'stopped before search'
    vertices = len({v for e in edges for v in e})
    assert w.folds == 2 + (3*(vertices+2) if edges else 0)
    assert w.projected == 2*(k-2) and w.joins == w.shared == w.pure == 0
    assert w.probes == 2*(172*k+36)
    print(k, 'groups', form, 'graph vertices', vertices, 'ports', len(rec.ports),
          'RUP', local, 'hybrid 1, folds', w.folds, work)


def check_remaining():
    """Each blocked lesson is present in some lifted repair, so no sound exclusion exists."""
    source = Recording([{1, 2}, {0, 1}, {0, 2}, {1}, {2}, {0}])
    u, v, p, q = source.blocked
    target, first, _ = split(source, {u, q})
    other, second, _ = split(source, {v, p})
    assert target.order == other.order
    check_shape(target, writer_pairs=True)
    for cover in (first, second):
        assert cover <= set(target.order) and target.last not in cover
        assert sum(map(len, cover)) == len(target.ports)
        assert frozenset().union(*cover) == target.ports
    assert set(target.blocked) <= first | second
    lessons, delete, _ = public(target)
    ids = {s: i for i, s in lessons.items()}
    for a, b in permutations(target.blocked, 2):
        if a & b:
            assert hybrid(lessons, delete, (ids[a], ids[b])) is None
    print('Two lifted repairs together use all', len(target.blocked), 'blocked lessons')


def check_family(k, edges):
    n, clauses, mark, ones = ternary(k, edges)
    size = len(clauses)
    assert size == 770*k + 181 + (4*(2*len(edges)//3 + 2) if edges else 0)
    assert all(len(set(map(abs, c))) == 3 for c in clauses)
    assert all(any((abs(i) in ones) == (i > 0) for i in c) for c in clauses)
    source, lessons = recording(n, clauses, mark)
    solution = repaired(clauses, ones, lessons)
    other = lessons['R1']
    check_public(k, edges, 'base', source, solution, size, other)
    target, lifted, copies = split(source, solution)
    single, = (t for t, j in copies.items() if j == other)
    del copies
    check_public(k, edges, 'both', target, lifted, size, single)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for k in (2, 3, 8):
        check_core(k)
    check_parities()
    for k, graph in [(2, list(combinations(range(4), 2))), (3, list(product(range(3), range(3, 6))))]:
        check_family(k, [])
        check_family(k, graph)
    print('One-line exclusion of a different blocked lesson without an opening row passed on all 8 records')
    check_remaining()
