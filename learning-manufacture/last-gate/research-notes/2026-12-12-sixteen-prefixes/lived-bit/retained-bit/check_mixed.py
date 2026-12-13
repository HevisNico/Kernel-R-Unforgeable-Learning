"""Cross-check the current PR 66 inputs, the row exclusions and a joint case."""
from collections import Counter
from itertools import combinations, permutations, product

from mixed import infer
from banks import bridges, compile_three, cycle_with_copies, family, sizes, witness
from pin_family import public, recording, repaired, split, ternary
from check import expected, replay
from safe_deletion import Recording
from three_pins import check_steps, hybrid
from reader import public_rows


def cross():
    """Compare partial methods on the same designated pair, before search."""
    for name, edges in [('direct', ()), ('parity', list(combinations(range(4), 2)))]:
        n, formula, mark, _ = ternary(2, edges)
        record, _ = recording(n, formula, mark)
        data = public(record)
        assert hybrid(*data) == 1
        left = infer(*data, retained=False)
        right = infer(*data, pins=False)
        assert left.bit == 1 and left.local_lines == 26 and not left.exclusions
        assert right.bit is None and not right.exclusions
        print('Section 13', name, 'ports', len(record.ports),
              'hybrid 1, exclusions alone abstain')

    for name, d, colors, edges, method in [
            ('triangle', 3, 2, None, 'matching'),
            ('links', 7, 3, bridges(3, 2)[1], 'propagation'),
            ('cycle', 11, 3, cycle_with_copies(5)[1], 'colors'),
            ('joined', 21, 3, cycle_with_copies(5, 2)[1], 'equality')]:
        n, formula, recipe = compile_three(family(1, d, 1, colors, edges))
        record, lessons = recording(n, formula, 1)
        data = public(record)
        assert hybrid(*data) is None
        left = infer(*data, retained=False)
        right = infer(*data, pins=False)
        assert left.bit is None and right.bit == 1
        assert right.exclusions == (method,)*sizes(d, colors)[0]
        word = witness(n, recipe, d, 1, colors)
        cover = repaired(formula, {i for i, bit in enumerate(word) if bit}, lessons)
        confirm(record, cover, 1)
        print('Retained', name, 'ports', len(record.ports), 'hybrid abstains,',
              len(right.exclusions), method, 'exclusions give 1')


def joined_instance():
    """Use disjoint sources X=1, Y=0, plus the four clauses for M=X xor Y."""
    p, first, x, model = ternary(2)
    d, links = cycle_with_copies(5, 2)
    q, second, recipe = compile_three(family(1, d, 0, 3, links))
    y, mark = p+1, p+q+1
    shifted = [tuple((p+abs(a))*(1 if a > 0 else -1) for a in c) for c in second]
    formula = first + shifted
    for pattern in product((0, 1), repeat=3):
        if sum(pattern) % 2:
            formula.append(tuple(-v if b else v for v, b in zip((x, y, mark), pattern)))

    def independent_cover(lessons):
        bits = witness(q, recipe, d, 0, 3)
        ones = model | {p+i for i, bit in enumerate(bits) if bit} | {mark}
        assert all(any((abs(i) in ones) == (i > 0) for i in c) for c in formula)
        return repaired(formula, ones, lessons)
    return mark, formula, independent_cover


def confirm(record, cover, bit):
    lessons, delete, pair = public(record)
    assert record.last not in cover and lessons[pair[bit]] in cover
    assert lessons[pair[1-bit]] not in cover
    tail = [i for i in lessons if i not in (*pair, delete)]
    order = [pair[bit], pair[1-bit]] + sorted(tail, key=lambda i: lessons[i] not in cover)
    end, log = replay(lessons, order)
    assert end == record.ports and {change for _, change in log if change} == cover


def joined():
    mark, formula, independent = joined_instance()
    base, lessons = recording(mark, formula, mark)
    data = public(base)
    assert hybrid(*data) is None
    local = infer(*data, retained=False)
    relational = infer(*data, pins=False)
    partial = infer(*data, relations=False)
    assert local.bit is relational.bit is partial.bit is None
    assert local.local_lines == partial.local_lines == 26 and not partial.exclusions
    assert relational.exclusions == ('equality',)*30
    print('Joined, hybrid alone, exclusions alone, both without relations all abstain')

    def both_orders(record):
        inputs, last, pair = public(record)
        for k in (0, 1):
            order = pair if k == 0 else pair[::-1]
            result = infer(inputs, last, order)
            assert result.bit == 1-k and result.local_lines == 26
            assert result.exclusions == ('equality',)*30
            assert order[1-result.bit] == pair[0]

    both_orders(base)
    cover = independent(lessons)
    confirm(base, cover, 1)
    target, lifted, copies = split(base, cover)
    both_orders(target)
    confirm(target, lifted, 1)
    assert copies[target.conflict()[0]] == base.conflict()[0]
    # The designated answer is harder than dropping a different blocked writer.
    alternative = lessons['R1']
    clone, = (c for c, j in copies.items() if j == alternative)
    for rec, other in [(base, alternative), (target, clone)]:
        inputs, last, (a, b) = public(rec)
        n, rows = public_rows(inputs, last, (a, b))
        names = [b, a] + [i for i in inputs if i not in (a, b, last)]
        writer = names.index(rec.order.index(other)) + 1
        assert other in rec.blocked and other not in rec.conflict()
        assert check_steps(n, rows[1:], [(-writer,)])
        print('Joined, ports', len(rec.ports), 'lessons', len(rec.order),
              '26 raw lines + 30 exclusions, bits 1 and 0, replay and other deletion passed')


def no_forced_choice():
    """Use the exact two-cover control at the end of Section 13."""
    source = Recording([{1, 2}, {0, 1}, {0, 2}, {1}, {2}, {0}])
    u, v, p, q = source.blocked
    record, first, _ = split(source, {u, q})
    other, second, _ = split(source, {v, p})
    assert other.order == record.order and set(record.blocked) <= first | second
    lessons, last, _ = public(record)
    names = {s: i for i, s in lessons.items()}
    count = 0
    for a, b in permutations(record.blocked, 2):
        if a & b:
            assert infer(lessons, last, (names[a], names[b])).bit is None
            count += 1
    assert count
    print('Two-cover control, blocked lessons', len(record.blocked),
          'ordered conflicts abstaining', count)


def truth_tables():
    # Test the forced-bit contract, including instances with two legal answers.
    universe = [tuple(i*x for i, x in enumerate(t, 1) if x)
                for t in product((-1, 0, 1), repeat=3)]
    results = Counter()
    for size in range(4):
        for f in combinations(universe, size):
            for m in (1, 2, 3):
                record, _ = recording(3, f, m)
                live = expected(3, f, m)
                prediction = infer(*public(record)).bit
                if prediction is not None and live:
                    assert live == {prediction}
                results[len(live), prediction is not None] += 1
    print('Mixed truth tables (live count, answered)', sorted(results.items()))


def small_forced_bits():
    # The unmodified small catalogue gives only abstentions for this
    # partial method. Also check families with actual forced-bit returns.
    counts = Counter()
    for rhs in product((0, 1, None), repeat=3):
        clauses = []
        for row, y in zip([(1, 2, 3), (2, 4, 5), (3, 4, 5)], rhs):
            if y is not None:
                for bits in product(range(2), repeat=3):
                    if sum(bits) % 2 != y:
                        clauses.append(tuple(-v if b else v for b, v in zip(bits, row)))
        rec, _ = recording(5, clauses, 1)
        result = infer(*public(rec))
        live = expected(5, clauses, 1)
        assert live == ({0, 1} if result.bit is None else {result.bit})
        counts[result.bit] += 1
    assert counts == {0: 4, 1: 4, None: 19}
    print('27 parity controls, forced 0 / forced 1 / abstain', counts[0], counts[1], counts[None])

    answers = Counter()
    for sign in (1, -1):
        for mask in range(64):
            clauses = [(-sign, 2, 3), (-sign, 4, 5)]
            clauses.extend((-a, -b) for j, (a, b) in enumerate(combinations(range(2, 6), 2))
                           if mask >> j & 1)
            n, triples, _ = compile_three(clauses)
            rec, _ = recording(n, triples, 1)
            result = infer(*public(rec))
            live = expected(n, clauses, 1)
            if result.bit is not None:
                assert live == {result.bit} and result.exclusions == ('matching',)
            answers[len(live), result.bit] += 1
    assert answers == {(2, None): 120, (1, None): 6, (1, 1): 1, (1, 0): 1}
    print('128 signed controls, forced 0 / forced 1 / abstain',
          answers[1, 0], answers[1, 1], answers[1, None] + answers[2, None])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    cross()
    joined()
    no_forced_choice()
    truth_tables()
    small_forced_bits()
