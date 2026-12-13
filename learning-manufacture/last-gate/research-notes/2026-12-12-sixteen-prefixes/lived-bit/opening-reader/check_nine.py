"""Check actual gain records separately from the cell-level truth tables."""
from itertools import product

from boards import CELLS, early, nine, predict, rotate
from cells import TRUE, FALSE
from check_physical import check_one
from prune import satisfies, solve


def main():
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for mask in range(1, 512):
        possible = {c for i, c in enumerate(CELLS) if (mask >> i) & 1}
        matrix = {c: ((1,), (1,)) if c in possible else ((1,), (-1,)) for c in CELLS}
        b = early(matrix, 1)
        assert any(b == int((a+d+int(a != 0)) % 3 == 0) for a, d in possible)
    print('Selector truth tables: 511 nonempty patterns.')
    records = {}
    matrices = {key: {c: TRUE if key == c else FALSE for c in CELLS} for key in CELLS}
    for matrix in matrices.values():
        check_one(matrix, 0, 1, records)
    count = 0
    for key, matrix in matrices.items():
        b, answers = nine(matrix, 0)
        assert all(rec[g.early] == b+2 for g, rec in records[key])
        for shift, (pos, gain) in answers.items():
            dest = rotate(key, shift)
            assert any(rec[pos] == gain for g, rec in records[dest])
            count += 1
    print('Independent physical records: all', count, 'positions and gains compatible.')
    calls = 0
    def public(matrix, n, g):
        nonlocal calls
        calls += 1
        return predict(matrix, n, g)

    examples = [(), ((1,), (-1,)), ((1,), (2,), (3,), (4,)),
                ((-1,), (-2,), (-3,), (-4,)),
                ((-1, 2), (-2, 3), (-3, 4), (-4, 1))]
    for f in examples:
        got = solve(f, 4, public, labels_only=True)
        good = {v for v in product((0, 1), repeat=4) if satisfies(f, v)}
        assert got in good if good else got is None
    print('Existing prefix loop: five correct decisions with', calls, 'public predictions.')


if __name__ == '__main__':
    main()
