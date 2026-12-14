"""Tests on physical recordings and a separate check of the counting argument."""
from collections import Counter
from itertools import product

from odd import active, scores, combine, cnf, accepts, prune
from wiring import Bits
from check_reads import Recording, propagate


def test_shape(t, order):
    rec = Recording(order)
    assert rec.conflict()
    assert set(rec.blocked) == {order[j] for j in t.labels}
    assert all(len(s) == 2 for s in rec.writers[:-1])
    hits = Counter(v for s in rec.blocked for v in s)
    assert all(sum(hits[v]-1 for v in s) in ((0, 1) if len(s) == 2 else (0,))
               for s in rec.blocked)
    return rec


def check_pins(t, order, selected):
    return propagate(order, [(pos, int(i in selected)) for i, pos in enumerate(t.switches)])


def constant(ok):
    s = Bits()
    if not ok:
        s.gates.append((s.one, s.one, s.one))
    return s


def cycles(p):
    cases = covers = answers = multiple = 0
    for feasible in product(range(2), repeat=p):
        t = combine([constant(ok) for ok in feasible])
        test_shape(t, t.base)
        for mask in product(range(2), repeat=p):
            cases += 1
            selected = {i for i in range(p) if mask[i]}
            w = check_pins(t, t.base, selected)
            opened = [i for i in range(p) if not (mask[i] or mask[(i+1) % p])]
            valid = (not any(mask[i] and mask[(i+1) % p] for i in range(p))
                     and all(feasible[i] for i in opened))
            assert (w is not None) == valid
            if w is None:
                continue
            assert len(opened) % 2 == 1
            if len(opened) == 1:
                assert active(p, opened[0]) == selected
            else:
                multiple += 1
            for pos, label in t.labels.items():
                assert label not in selected or pos in w
                answers += 1
            covers += 1
    print('Cycle', p, 'switch cases', cases, 'repairs', covers,
          'with several open edges', multiple, 'blocked answers', answers)


def inputs():
    # The two trits form a word in a set of size nine.
    systems = []
    for i in range(9):
        s = Bits()
        for h in range(2):
            rails = s.input(h)
            s.gates.append((rails[(i // 3**h) % 3], s.zero, s.one))
        systems.append(s)
    t = combine(systems, n=2)
    assert len(t.changes) == 54
    safe_switches = Counter()
    for x in product(range(3), repeat=2):
        order = t.order(x)
        test_shape(t, order)
        value = x[0]+3*x[1]
        assert all(t.changes[i][0] in (0, 1) for i in t.changes)
        for i in range(9):
            chosen = active(9, i)
            w = check_pins(t, order, chosen)
            assert (w is not None) == (value == i)
            if w is not None:
                assert all(pos in w for pos, a in t.labels.items() if a in chosen)
                safe_switches[sum(pos not in w for pos in t.switches)] += 1
    assert safe_switches == {5: 9}
    print('Nine outputs,', len(order), 'lessons, 54 varying, 5 of 9 switches safe for every word')


def count_weights():
    cases = 0
    for p in (3, 5, 7, 9):
        h = p//2
        for weights in product(range(3), repeat=p):
            total = sum(weights)
            if not total:
                continue
            cases += 1
            loss = scores(weights)
            assert sum(loss) == total*h
            chosen = max(range(p), key=loss.__getitem__)
            assert loss[chosen]*p >= h*total
            for i in range(p):
                if loss[i]*p < h*total:
                    assert chosen != i
        assert scores([1]*p) == [h]*p
    print('Mass identity and strict threshold checked for', cases, 'weight vectors')


def formula():
    # Two independent checks. First pin known prefix predicates. Then
    # run the full prefix reduction with a small exhaustive test oracle.
    clauses = [(1,), (-2,), (3,), (4,), (-1, 3)]
    true = (1, 0, 1, 1)
    assert [w for w in product(range(2), repeat=4) if accepts(w, clauses)] == [true]
    t = combine([cnf(4, clauses, z) for z in [(0,), (1, 0), (1, 1)]])
    test_shape(t, t.base)
    for i in range(3):
        w = check_pins(t, t.base, active(3, i))
        assert (w is not None) == (i == 1)

    calls = 0

    def oracle(order):
        # Only the public supports enter this oracle. Branch on a smallest
        # uncovered port after unit propagation. An empty set of repairs
        # allows every blocked target.
        nonlocal calls
        calls += 1
        rec = Recording(order)
        incident = {v: [] for v in rec.ports}
        for i, ts in enumerate(order[:-1]):
            for v in ts:
                incident[v].append(i)

        def search(known, pending):
            known = known.copy()
            while pending:
                i, value = pending.pop()
                if known[i] >= 0:
                    if value != known[i]:
                        return None
                    continue
                known[i] = value
                for v in order[i]:
                    row = incident[v]
                    used = sum(known[j] == 1 for j in row)
                    free = [j for j in row if known[j] == -1]
                    if used > 1 or (not used and not free):
                        return None
                    if used:
                        pending.extend((j, 0) for j in free)
                    elif len(free) == 1:
                        pending.append((free[0], 1))
            if -1 not in known:
                assert all(sum(known[i] for i in row) == 1 for row in incident.values())
                return {i for i, value in enumerate(known) if value}
            choices = min((tuple(i for i in row if known[i] == -1)
                           for row in incident.values() if any(known[i] == -1 for i in row)),
                          key=len)
            for i in choices:
                out = search(known, [(i, 1)])
                if out is not None:
                    return out
            return None

        start = [(row[0], 1) for row in incident.values() if len(row) == 1]
        writers = search([-1]*(len(order)-1), start) or set()
        blocked = set(rec.blocked)
        return {next(i for i, t in enumerate(order) if t in blocked and i not in writers): 1}

    assert prune(4, clauses, 5, oracle) == true
    assert calls == 8
    print('Prefix pruning recovered the unique 4-bit solution in', calls, 'p=5 calls')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    cycles(3)
    cycles(5)
    inputs()
    count_weights()
    formula()
