"""Repair by replacing only writers connected to D. Independent finite checks."""
from itertools import combinations
from check import build, replay, expected, product


def repair(lessons, log, delete, protect=()):
    """Return one repaired writer set keeping the protected old writers, or None.

    Only invokes replacement at uncovered ports of displaced writers. Worst-case
    exponential for three incidences per port. No reset inside the search.
    """
    owner = {p:i for i,changes in log for p in changes}
    old = set(owner.values())
    assert delete in old and set(protect) <= old
    if delete in protect:
        return None
    alt = {p:[] for p in owner}
    for i,ports in lessons.items():
        if i not in old and ports <= owner.keys():
            for p in ports:
                alt[p].append(i)
    locked = {p for i in protect for p in lessons[i]}
    pending = [({delete},set(),set(lessons[delete]),set())]
    while pending:
        lost, added, owed, filled = pending.pop()
        if not owed:
            return (old-lost) | added
        def options(p):
            return [i for i in alt[p] if lessons[i].isdisjoint(filled | locked)]
        choices = min((options(p) for p in sorted(owed)), key=len)
        for i in choices:
            writes = lessons[i]
            newly = {owner[p] for p in writes} - lost
            due = owed.union(*(lessons[j] for j in newly)) - writes
            pending.append((lost | newly, added | {i}, due, filled | writes))
    return None


def verify():
    N = 0
    clauses = [tuple(i*s for i,s in enumerate(row,1) if s)
               for row in product((-1,0,1),repeat=3)]
    for size in range(4):
        for F in combinations(clauses,size):
            for x in (1,2,3):
                L, orders = build(3,F,x)
                for b,o in enumerate(orders):
                    W, log = replay(L,o)
                    Q = repair(L,log,'D',{f'A{b}'})
                    assert (Q is not None) == (b in expected(3,F,x))
                    if Q is not None:
                        seq = o[:2]+tuple(sorted(Q-set(o[:2])))+tuple(sorted(L.keys()-Q-set(o[:2])-{'D'}))
                        assert len(seq) == len(L)-1 and 'D' not in seq and replay(L,seq)[0] == W
                    N += 1
    print('Checks of repair with the first writer protected:', N)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
