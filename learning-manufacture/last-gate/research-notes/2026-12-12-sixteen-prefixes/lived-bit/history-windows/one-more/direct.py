"""Direct signed exact-one to M2. Each measured triple starts on a literal."""
from collections import defaultdict
from pathlib import Path
import sys

WIN = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(WIN), str(WIN/'first-bit'), str(WIN/'witness')]
from history_windows import Instance
from partial import Layout


def compile_rows(n, constraints, marked=1, *, labels_only=False):
    """Same orientation and replay interface as history_windows, no fixed readings."""
    assert 1 <= marked <= n
    t = 1
    selectors = tuple((2*i, 2*i+1) for i in range(1, n+1))  # negative, positive
    rows, labels = [], []
    nxt = 2*n+2

    def indicator(literal):
        return selectors[abs(literal)-1][int(literal > 0)]

    def equation(first, second, third, literal):
        labels.append(literal)
        assert first == indicator(literal)
        rows.append((first, second, third))

    for i, (lo, hi) in enumerate(selectors, 1):
        # Even a sign absent from the source has two different occurrences.
        equation(hi, lo, -t, i)
        equation(lo, hi, -t, -i)
    for row in map(tuple, constraints):
        assert len(row) in (2, 3) and len({abs(i) for i in row}) == len(row)
        assert all(1 <= abs(i) <= n for i in row)
        a, b = map(indicator, row[:2])
        if len(row) == 2:
            equation(a, b, -t, row[0])
        else:
            equation(a, b, -nxt, row[0])
            equation(indicator(row[2]), nxt, -t, row[2])
            nxt += 1

    if labels_only:
        # Speed up repeated tests that consume only literal labels.
        return Layout(None, {}, dict(enumerate(labels+[-marked, -marked])))

    slots, cycles = [], defaultdict(list)

    def slot(wire, extra=None, sign=1):
        cycles[wire].append(len(slots))
        slots.append((wire, extra, sign))

    for j, row in enumerate(rows):
        for v in row:
            slot(abs(v), ('row', j), int(v > 0))
    for last in (False, True):
        for b, wire in enumerate(selectors[marked-1]):
            slot(wire, ('last',) if last else ('read', b))
        slot(t)
        labels.append(-marked)

    pred = {}
    for cycle in cycles.values():
        assert len(cycle) >= 2
        pred.update(zip(cycle, cycle[-1:]+cycle[:-1], strict=True))
    opening = tuple(frozenset([('start',), ('read', 1-b)]) for b in (0, 1))
    pairs = [opening]
    for i, (_, extra, sign) in enumerate(slots):
        rails = [{('pivot', i), ('eq', pred[i])}, {('pivot', i), ('eq', i)}]
        if extra is not None:
            rails[sign].add(extra)
        pairs.append(tuple(map(frozenset, rails)))
    reporters = tuple(frozenset([('read', b)]) for b in (0, 1))
    universe = frozenset.union(*(s for pair in pairs for s in pair))
    board = Instance(tuple(pairs), reporters, frozenset([('last',)]), universe,
                     tuple(x[0] for x in slots), tuple(rows), selectors, t)
    assert len(labels)*3 == len(slots) and len(universe) == 2+7*len(labels)
    return Layout(board, {}, dict(enumerate(labels)))
