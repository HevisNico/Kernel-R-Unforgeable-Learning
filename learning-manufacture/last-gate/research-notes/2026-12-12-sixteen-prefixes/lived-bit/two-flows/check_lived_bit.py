"""Replay both signs with the build and replay functions in ../check.py."""
import importlib.util
from itertools import product
from pathlib import Path

from two_flows import network


def check_replay(code, bit):
    sign = 1 if bit else -1
    C, i = network([(0, 1)], [(sign,) * 3], [bit], [0, 1], ([3], [2]), (4, 3))
    assert C.valid() and int(C.val[i]) == bit
    L, orders = code.build(len(C.val) - 1, C.cnf, i)
    universe = frozenset.union(*L.values())
    logs = []
    for start, order in enumerate(orders):
        end, log = code.replay(L, order)
        assert end == universe and log[-1] == ('D', {'d'})
        assert code.replay(L, order[:-1])[0] == universe - {'d'}
        assert len(order) == len(L) and set(order) == set(L)
        assert order[:2] == ('A' + str(start), 'A' + str(1 - start))
        assert code.replay(L, order[:4])[0] == {'v', 'r0', 'r1'}
        logs.append(log)
    assert logs[0][4:] == logs[1][4:]
    cover = {f'A{bit}', f'N{bit}'}
    cover.update(f'L{j}' for j in range(len(C.cnf) + 2))
    for j, c in enumerate(C.cnf):
        k = next(k for k, u in enumerate(c) if C.lit(u))
        cover.add(('B' if k else 'H') + str(j))
        cover.add(f'Q{j}.{k}')
        for h, u in enumerate(c):
            v = int(C.val[abs(u)])
            slot = f'{j}.{h}'
            cover.add(('T' if v else 'F') + slot)
            if h != k:
                cover.add('Z' + slot)
                cover.add(f'P{v}.' + slot)
    cover.add(('T' if bit else 'F') + 'read')
    assert sum(len(L[t]) for t in cover) == len(universe)
    assert frozenset.union(*(L[t] for t in cover)) == universe
    first = orders[bit][:2]
    repair = first + tuple(sorted(cover - set(first))) + tuple(sorted(set(L) - cover - set(first) - {'D'}))
    assert len(repair) == len(L) - 1 and set(repair) == set(L) - {'D'}
    end, log = code.replay(L, repair)
    assert end == universe and {name for name, w in log if w} == cover
    print('Original M2 replay, bit', bit, 'ports', len(universe),
          'lessons', len(L), 'missing before D', len(L['D']))


def check_affine():
    legal = [(0, 0, 0), (1, 0, 1), (0, 1, 1)]
    clauses = [(-1, 3), (-2, 3), (-1, -2), (1, 2, -3)]

    def val(t, literal):
        return int(t[abs(literal) - 1] == (literal > 0))
    for t in product(range(2), repeat=3):
        assert (t in legal) == all(any(val(t, u) for u in row) for row in clauses)
    count = 0
    for row in clauses:
        for i in range(len(row)):
            y = [int(next(j for j, u in enumerate(row) if val(t, u)) == i) for t in legal]
            assert all(y[j] == y[0] + a * (y[1] - y[0]) + b * (y[2] - y[0]) for j, (a, b, c) in enumerate(legal))
            count += 1
    print('Integer affine witness indicators', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    check_affine()
    path = Path(__file__).resolve().parents[1] / 'check.py'
    spec = importlib.util.spec_from_file_location('lived_bit_check', path)
    code = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(code)
    for bit in (0, 1):
        check_replay(code, bit)
