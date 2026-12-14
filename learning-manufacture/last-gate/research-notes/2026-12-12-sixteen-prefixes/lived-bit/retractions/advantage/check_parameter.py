"""Independent finite tests of both reductions for the defect parameter."""
from itertools import combinations, product

from parameter import Index, embed, conflict_rows
from check_defects import recordings, covers
from check_cycle import Recording


def all_repairs(rec):
    """Branch on an undecided physical lesson, propagating exact-one rows."""
    order = rec.order[:-1]
    incident = {v: [] for v in rec.ports}
    for i, t in enumerate(order):
        for v in t:
            incident[v].append(i)

    def visit(values, todo):
        values = values.copy()
        while todo:
            i, b = todo.pop()
            if values[i] != -1:
                if values[i] != b:
                    return
                continue
            values[i] = b
            for v in order[i]:
                row = incident[v]
                used = sum(values[j] == 1 for j in row)
                free = [j for j in row if values[j] == -1]
                if used > 1 or (not used and not free):
                    return
                if used:
                    todo.extend((j, 0) for j in free)
                elif len(free) == 1:
                    todo.append((free[0], 1))
        if -1 not in values:
            assert all(sum(values[j] for j in row) == 1 for row in incident.values())
            yield frozenset(t for t, b in zip(order, values) if b)
        else:
            i = values.index(-1)
            for b in (0, 1):
                yield from visit(values, [(i, b)])

    yield from visit([-1]*len(order), [(row[0], 1) for row in incident.values() if len(row) == 1])


def patterns():
    count = solutions = 0
    for sizes, edges in [((1, 2, 2), [(0, 1), (0, 2), (1, 2)]),
                         ((2, 2, 2), [(0, 1), (1, 2)])]:
        choices = [(e, ab) for e in edges for ab in product(*(range(sizes[i]) for i in e))]
        for mask in product(range(2), repeat=len(choices)):
            allowed = {e: set() for e in edges}
            for bit, (e, ab) in zip(mask, choices):
                if bit:
                    allowed[e].add(ab)
            expected = sum(all((w[i], w[j]) in allowed[i, j] for i, j in edges)
                           for w in product(*map(range, sizes)))
            rec = Recording(embed(sizes, allowed))
            rows = conflict_rows(rec)
            actual = list(all_repairs(rec))
            assert len(actual) == expected
            assert all(len(t) == 2 for t in rec.writers[:-1])
            assert all(sum(v in rows for v in t) <= int(len(t) == 2) for t in rec.blocked)
            for cover in actual:
                assert sum(not cover.intersection(pair) for pair in rows.values()) == 2*len(edges)
            count += 1
            solutions += len(actual)
    print('Pattern instances', count, 'embeddings and physical covers', solutions,
          'exactly two defects per pattern edge')


def intervals():
    tested = compressed = guesses = 0
    for n in range(1, 6):
        for rec in recordings(n):
            tested += 1
            solutions = set(covers(rec))
            index = Index(rec)
            for w in solutions:
                defects, cuts = index.certificate(w)
                assert index.valid(defects, cuts)
                assert index.recover(cuts) in solutions
                compressed += 1
            if n > 3:
                continue
            # Include false guesses for both the defect set and the runs.
            rows = conflict_rows(rec)
            for mask in product(range(2), repeat=index.n-1):
                cuts = [i+1 for i, x in enumerate(mask) if x]
                w = index.recover(cuts)
                defect = {v for v, pair in rows.items() if not w.intersection(pair)}
                for d in range(len(rows)+1):
                    for subset in combinations(rows, d):
                        ok = len(cuts) <= 8*d and w in solutions and set(subset) == defect
                        assert index.valid(subset, cuts) == ok
                        guesses += 1
    print('Indexed', tested, 'records, compressed', compressed,
          'repairs, checked', guesses, 'candidate certificates')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    patterns()
    intervals()
