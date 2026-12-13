"""Prune one of nine SAT prefixes with one answer on each rotated board."""
from collections import Counter
from cells import build, CELLS


def rotate(cell, shift):
    return tuple((i+d) % 3 for i, d in zip(cell, shift, strict=True))


def strikes(grid, predictions):
    scores = Counter()
    for pos, gain in predictions:
        scores.update(grid.excluded(pos, gain))
    return scores


def discard(matrix, n, predict, *, labels_only=False):
    """The promise concerns eight individual successes only in the sole-cell case.

    The test oracle below is exponential. The reduction never checks whether
    a prediction is correct or whether a particular cell has any solution.
    """
    vetoes = Counter()
    for shift in CELLS:
        moved = {rotate(key, shift): f for key, f in matrix.items()}
        g = build(moved, n, labels_only=labels_only)
        ans = predict(moved, n, g)
        if (isinstance(ans, tuple) and len(ans) == 2 and
                all(type(x) is int for x in ans)):
            bad = g.excluded(*ans)
        else:
            bad = set(CELLS)
        vetoes.update(ij for ij in CELLS if rotate(ij, shift) in bad)
    assert sum(vetoes.values()) >= 18
    k = max(CELLS, key=lambda ij: vetoes[ij])
    assert vetoes[k] >= 2
    return k


def satisfies(f, word):
    return all(any(word[abs(i)-1] == (i > 0) for i in clause) for clause in f)


def solve(f, n, predict, *, labels_only=False):
    """Return one assignment or None. One permanent deletion at a time."""
    f = tuple(map(tuple, f))
    assert all(1 <= abs(i) <= n for row in f for i in row)

    def pin(prefix):
        return f + tuple((i if bit else -i,) for i, bit in enumerate(prefix, 1))

    pool = [()]
    for _ in range(n):
        pool = [prefix+(v,) for prefix in pool for v in (0, 1)]
        while len(pool) > 8:
            matrix = dict(zip(CELLS, map(pin, pool[:9]), strict=True))
            bad = discard(matrix, n, predict, labels_only=labels_only)
            del pool[CELLS.index(bad)]
    return next((w for w in pool if satisfies(f, w)), None)
