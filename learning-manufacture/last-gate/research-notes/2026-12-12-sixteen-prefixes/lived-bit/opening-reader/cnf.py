"""Direct clause interface to the same reader. Variables are one-based."""
from affine import guards
from reader import Work, choose


def bit(clauses, mark=1, work=None):
    """Preserve at least one model if any exists. Other bits are free."""
    work = work if work is not None else Work()
    bad = guards(clauses, mark)
    work.inputs = len({v >> 1 for c in bad for v in c} | {1})
    return choose(bad, work)


def solve(clauses, n, trace=None, *, openings=False):
    """Use one safe choice per variable and check the resulting full word.

    With openings=True, compile every residual 3-CNF into a fresh M2 cell
    using the published compiler. No source variables are given to read().
    """
    if type(n) is not int or n < 0:
        raise ValueError('Bad variable count.')
    original = [tuple(c) for c in clauses]
    if any(type(x) is not int or not 1 <= abs(x) <= n for c in original for x in c):
        raise ValueError('Literal outside the declared range.')
    if openings:
        from pathlib import Path
        import sys
        base = Path(__file__).resolve().parent.parent
        if not (base / 'check.py').is_file():
            raise ValueError('Run the physical adapter inside the lived-bit directory tree.')
        sys.path.insert(0, str(base))
        from check import build
        from reader import read
        if any(len(c) > 3 for c in original):
            raise ValueError('The physical adapter needs clauses of length at most three.')
    live, word = original, []
    for mark in range(1, n + 1):
        stats = Work()
        if openings:
            lessons, orders = build(n, live, mark)
            b = read(lessons, 'D', orders[0][:2], stats)
        else:
            b = bit(live, mark, stats)
        if trace is not None:
            trace.append(stats)
        word.append(b)
        lit = mark if b else -mark
        live = [tuple(v for v in c if v != -lit) for c in live if lit not in c]
        if () in live:
            return None
        if not live:
            word.extend([0] * (n - mark))
            break
    if all(any(word[abs(x) - 1] == (x > 0) for x in c) for c in original):
        return tuple(word)
    return None
