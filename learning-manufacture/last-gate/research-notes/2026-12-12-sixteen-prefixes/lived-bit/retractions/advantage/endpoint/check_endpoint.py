"""Finite checks for the masked compiler and reduction. Assertions required."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random
import sys

from paths import Label, compile_order, pin_choices, projections, parity, pack
from recover import State, Tables, candidates, isolate, bucket, from_cnf

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_parameter import all_repairs, Recording
from check_reads import propagate
from check_cycle import test_shape


def solutions(t):
    return [w for w in product(*map(range, t.sizes)) if t.accepts(w)]


def check_recordings():
    instances = []
    for key in product(range(2), repeat=4):
        instances.append(Tables(1, (2, 2), ((0, 1, key[:2], key[2:]),)))
    # Multiple links, repeated values, missing levels and three tables.
    instances.extend([
        Tables(1, (2, 2), ((0, 1, (2, 3), (3, 4)),)),
        Tables(1, (2, 2, 2), ((0, 1, (1, 0), (0, 1)), (1, 2, (0, 2), (2, 0)))),
        Tables(2, (3, 2), ((0, 1, (7, 3, 1), (3, 7)), (0, 1, (2, 5, 1), (5, 2)))),
        Tables(2, (2, 3), ()),
    ])
    records = covers = answers = tags = marked = 0
    counts = set()
    for inst in instances:
        possible = solutions(inst)
        counts.add(len(possible))
        # For each fixed tuple and tag, intersect the four possible truth
        # tables of the one observable bit across every mask and occurrence.
        choices = defaultdict(lambda: {0, 1, 2, 3})
        lengths = set()
        for mask in range(1 << (inst.width*len(inst.sizes))):
            t = compile_order(inst.width, inst.sizes, inst.links, mask)
            lengths.add(len(t.base))
            rec = test_shape(t, t.base)
            brute = set(all_repairs(rec))
            assert len(brute) == len(possible)
            seen = set()
            for word in product(*map(range, inst.sizes)):
                pins = pin_choices(t, inst.width, inst.sizes, mask, word)
                w = propagate(t.base, pins)
                assert (w is not None) == inst.accepts(word)
                if w is None:
                    continue
                actual = frozenset(t.base[i] for i in w)
                assert actual in brute and actual not in seen
                seen.add(actual)
                b = projections(mask, word, inst.width)
                phase = sum(b) % 2
                assert phase == parity(mask & pack(word, inst.width))
                for pos, entry in t.labels.items():
                    answers += 1
                    if entry.mark is not None and word[entry.mark[0]] == entry.mark[1]:
                        marked += 1
                        continue
                    i = entry.tag[0]
                    bit = b[i] if i >= 0 else 0
                    options = choices[word, entry.tag]
                    # If the baseline predicts a writer, it must really write.
                    if pos not in w:
                        options.intersection_update(v for v in range(4) if (v >> bit) & 1 == phase)
                    assert options
            assert seen == brute
            records += 1
            covers += len(seen)
        # Some bit comparisons may need fewer equality boundaries.
        assert min(lengths) >= 1 << inst.width
        tags += len(choices)
    assert {0, 1, 2}.issubset(counts)
    print('Physical recordings', records, 'covers', covers, 'blocked answers', answers,
          'marked hits', marked, 'consistent tuple/tag tests', tags)


def check_recursive():
    # Test every single-row restriction at each of three tables, twice.
    base = Tables(2, (3, 3, 2), ((0, 1, (1, 0, 1), (0, 1, 1)),
                                 (1, 2, (0, 1, 1), (1, 0))))
    cases = 0

    def visit(s, depth):
        nonlocal cases
        parent = solutions(s.instance())
        if depth == 0:
            return
        for i, group in enumerate(s.rows):
            for a in range(len(group)):
                c = s.child(i, [a], 1)
                expected = sorted(s.original(x) for x in parent if x[i] == a)
                actual = sorted(c.original(x) for x in solutions(c.instance()))
                assert actual == expected
                cases += 1
                visit(c, depth-1)

    visit(State(base), 2)
    # Force the mark branch repeatedly, alternating the table being extended.
    one = Tables(2, (4, 4, 4), ((0, 1, (1, 1, 1, 0), (2, 0, 2, 2)),
                                (1, 2, (1, 1, 1, 1), (0, 0, 1, 0))))
    calls = []

    def observe(t):
        chosen, = solutions(t)
        i = len(calls) % 3
        calls.append(i)
        hist = [Counter() for _ in range(3)]
        hist[i][chosen[i]] = 10
        return [], hist

    assert State(one).solve(1, observe) == (3, 1, 2)
    print('Restriction checks', cases, 'verified recovery after', len(calls), 'mark steps')


def check_decoder():
    rng = Random(87)
    sizes = (4, 4, 4)
    chosen = (3, 2, 1)
    for skip in (-1, 0, 1, 2):
        def ask(mask):
            b = projections(mask, chosen, 2)
            v = sum(b) % 2
            if skip >= 0:
                v ^= b[skip]
            return Label((skip, v))

        words, _ = candidates(2, sizes, ask, 8, rng.getrandbits)
        assert chosen in words
    # Use physical reply labels from the two complementary phase signals.
    t = Tables(1, (2, 2), ((0, 1, [2, 3], [3, 4]),))
    target, = solutions(t)
    tags = {}
    for mask in range(4):
        model = compile_order(t.width, t.sizes, t.links, mask)
        phase = parity(mask & pack(target, 1))
        cover, = all_repairs(Recording(model.base))
        pos = next(i for i, label in model.labels.items()
                   if label == Label((-1, 'not R' if phase else 'R'))
                   and model.base[i] not in cover)
        tags[mask] = bucket(t, mask, lambda order: pos)
    words, _ = candidates(1, t.sizes, tags.__getitem__, 6, rng.getrandbits)
    assert target in words
    print('List decoding recovered a full frequency, all one-block omissions and a physical transcript')


def check_hash():
    rng = Random(87)
    original = Tables(1, (2, 2), ((0, 1, (1, 1), (0, 1)),))
    cases = 0
    for _ in range(40):
        masks = [rng.randrange(4) for _ in range(rng.randint(1, 3))]
        target = rng.randrange(1 << len(masks))
        t = isolate(original, masks, target)
        expected = [w for w in solutions(original)
                    if pack([parity(m & pack(w, 1)) for m in masks], 1) == target]
        actual = [w[:2] for w in solutions(t)]
        assert expected == actual
        cases += 1
    print('Affine filter checks', cases, 'including multiple one-bit chunks')


def check_grouping():
    rng = Random(87)
    for n in (4, 5):
        for trial in range(10):
            clauses = [tuple((1-2*rng.randrange(2))*rng.randint(1, n)
                             for _ in range(rng.randint(1, 3))) for _ in range(7)]
            if trial == 0:
                clauses.append(())
            t, rows = from_cnf(n, clauses, 4)
            expected = {z for z in range(1 << n)
                        if all(any(((z >> (abs(v)-1)) & 1) == (v > 0) for v in clause)
                               for clause in clauses)}
            found = []
            for word in solutions(t):
                z = 0
                for i, x in enumerate(word):
                    z |= rows[i][x]
                found.append(z)
            assert sorted(expected) == sorted(found)
    print('Grouped 3-CNF checks', 20, 'with bijective tuple decoding')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_recordings()
    check_recursive()
    check_decoder()
    check_hash()
    check_grouping()
