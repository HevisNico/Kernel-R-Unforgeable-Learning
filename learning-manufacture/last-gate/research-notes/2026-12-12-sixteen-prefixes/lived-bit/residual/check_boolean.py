"""Check the all-fields obstruction and a control where iterative exclusion succeeds."""

from itertools import combinations, product

from boolean_blocks import add_block, compile_boolean, example
from check_residual import check_replays, check_shape, control_matrix, replay
from linear_choice import equal_pair, exclusions
from tables import Recording, Tables, compile_formula, lift, wire


def count_models(n, clauses):
    """Count all assignments by ordinary case splitting, tracking unused variables."""
    while clauses:
        short = min(clauses, key=len)
        if not short:
            return 0
        if len(short) > 1:
            v = abs(short[0])
            return sum(count_models(n, [*clauses, (x,)]) for x in (v, -v))
        x, = short
        n -= 1
        clauses = [tuple(i for i in c if i != -x) for c in clauses if x not in c]
    return 1 << n


def signed_tables(t):
    """Fix each possible local tuple. Complete every other marginal over the integers."""
    total = 0
    for keys, options in t.tables:
        for chosen in options:
            target = dict(zip(keys, chosen))
            total += 1
            for other, allowed in t.tables:
                word = tuple(target.get(i, 0) for i in other)
                if word in allowed:
                    continue
                # A replacement uses two positions outside the prescribed triple.
                i, j = [a for a, v in enumerate(other) if v not in target][:2]
                variants = [tuple(x ^ (a in flip) for a, x in enumerate(word))
                            for flip in ((i,), (j,), (i, j))]
                assert all(row in allowed for row in variants)
                for pos, key in enumerate(other):
                    if key in target:
                        assert all(row[pos] == target[key] for row in variants)
                    for bit in (0, 1):
                        assert sum(weight for row, weight in zip(variants, (1, 1, -1))
                                   if row[pos] == bit) == int(word[pos] == bit)
    return total


def all_fields():
    clauses = example()
    pairs = [p for c in clauses for p in combinations(map(abs, c), 2)]
    assert len(set(pairs)) == len(pairs) == 31*30//2
    assert count_models(31, clauses) == 1
    t = Tables()
    add_block(t, range(1, 32), clauses)
    rec, blocked, owners = wire(t)
    check_shape(rec, writer_pairs=True)
    bits = t.evaluate(dict.fromkeys(t.values, 0))
    cover = lift(bits, blocked, owners)
    lessons = dict(enumerate(rec.order[:-1]))
    end, log = replay(lessons, sorted(lessons, key=lambda i: lessons[i] not in cover))
    assert end == rec.ports and {change for _, change in log if change} == cover
    print('Unique all-zero word on 31 variables, clauses', len(clauses))
    print('Integer marginal checks for prescribed clause tuples', signed_tables(t))
    print('Ports', len(rec.ports), 'blocked', len(rec.blocked),
          'safe deletions', len(set(rec.blocked) - cover))
    for p in (2, 3, 5, 7):
        assert equal_pair(rec, p) is None
        assert next(exclusions(rec, p), None) is None
        print('No exclusion, field', p)


def small_link():
    # A small unique block checks just the Boolean wiring, independent of expansion.
    block = [tuple(i*s for i, s in enumerate(signs, 1))
             for signs in product((-1, 1), repeat=3) if signs != (1, 1, 1)]
    assert count_models(3, block) == 1
    source = [(1, 2, -3)]
    t = compile_boolean(3, source, 3, block)
    rec, blocked, owners = wire(t)
    check_shape(rec, writer_pairs=True)
    _, count = check_replays(t, rec, blocked, owners, source)
    assert count == 7
    print('Boolean occurrence links, covers replayed', count)


def iterate():
    clauses = [tuple(s*i for i, s in enumerate(signs, 1))
               for signs in product((-1, 1), repeat=3)][:-1]
    t = compile_formula(3, clauses, control_matrix(3))
    rec, blocked, owners = wire(t)
    used, count = check_replays(t, rec, blocked, owners, clauses)
    assert count == 1
    passes = []
    while rec.conflict() is not None:
        drop = set(exclusions(rec, 3))
        assert drop and not drop & used
        passes.append(len(drop))
        rec = Recording(w for w in rec.order if w not in drop)
    assert not set(rec.blocked) - used
    print('Field 3 control, deletions per pass', passes, 'remaining blocked', len(rec.blocked))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    small_link()
    iterate()
    all_fields()
