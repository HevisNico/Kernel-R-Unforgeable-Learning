"""Check removal of gates on small deterministic circuits with shared inputs."""

from itertools import product


def range_mask(column, sample):
    return sum(1 << x for x in set(column[i] for i in sample))


def values(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def evaluate(inputs, gates):
    cols = list(zip(*inputs))
    for a, b, table in gates:
        cols.append(tuple(table[x][y] for x, y in zip(cols[a], cols[b])))
    return cols


def inspect_box(inputs, gates, cols, masks):
    """Compare the full range check with its restricted computation."""
    n = len(inputs[0])
    ranges = [values(m) for m in masks]
    live = set()
    for i, (a, b, tab) in enumerate(gates, n):
        if any(tab[x][y] not in ranges[i] for x in ranges[a] for y in ranges[b]):
            live.add(i)
    for i in range(len(cols) - 1, n - 1, -1):
        if i in live:
            a, b, _ = gates[i - n]
            live.update((a, b))

    active = [i for i, row in enumerate(inputs)
              if all(x in ranges[j] for j, x in enumerate(row))]
    work = {j: {i: row[j] for i, row in enumerate(inputs)} for j in range(n)}
    paid = 0
    for j, (a, b, tab) in enumerate(gates, n):
        if j not in live:
            continue
        xs, ys = ranges[a], ranges[b]
        if all(tab[x][y] == tab[x][ys[0]] for x in xs for y in ys):
            work[j] = {i: tab[work[a][i]][ys[0]] for i in active}
        elif all(tab[x][y] == tab[xs[0]][y] for x in xs for y in ys):
            work[j] = {i: tab[xs[0]][work[b][i]] for i in active}
        else:
            paid += 1
            work[j] = {i: tab[work[a][i]][work[b][i]] for i in active}
        active = [i for i in active if work[j][i] in ranges[j]]

    target = [i for i in range(len(inputs)) if all(col[i] in r for col, r in zip(cols, ranges))]
    assert active == target
    return paid, tuple(active)


def check_dags():
    inputs = list(product(range(2), repeat=3))
    tables = [((a, b), (c, d)) for a, b, c, d in product(range(2), repeat=4)]
    histogram = [0] * 4
    samples = 0
    for left, right, root in product(tables, repeat=3):
        gates = [(0, 1, left), (1, 2, right), (3, 4, root)]
        cols = evaluate(inputs, gates)
        legal = [i for i, x in enumerate(cols[-1]) if x]
        cache = {}
        for subset in range(1, 1 << len(legal)):
            sample = [i for j, i in enumerate(legal) if (subset >> j) & 1]
            masks = tuple(range_mask(col, sample) for col in cols)
            if masks not in cache:
                cache[masks] = inspect_box(inputs, gates, cols, masks)
            paid, accepted = cache[masks]
            assert set(sample) <= set(accepted) <= set(legal)
            histogram[paid] += 1
            samples += 1
    print(f"Shared-input DAGs: 4096 gate triples, {samples} nonempty accepting slices,"
          f" residual costs 0..3: {histogram}")


def check_masks():
    # Compare (a, b, a, b) with four freely supplied bits.
    # A packed flag is 2*valid + mask. The two final masks always agree.
    inputs = list(product(range(2), repeat=6))
    compare = [[2 * int(x == y) + x for y in range(4)] for x in range(4)]
    join = [[(x & y & 2) | ((x ^ y) & 1) for y in range(4)] for x in range(4)]
    common = [(i % 2, i + 2, compare) for i in range(4)] + [(6, 7, join), (8, 9, join)]
    results = []
    for test_mask in (False, True):
        table = [[int(bool(x & y & 2) and (not test_mask or (x ^ y) & 1 == 0))
                  for y in range(4)] for x in range(4)]
        gates = common + [(10, 11, table)]
        cols = evaluate(inputs, gates)
        sample = [i for i, row in enumerate(inputs) if row[2:] == row[:2] * 2]
        assert [i for i, x in enumerate(cols[-1]) if x] == sample
        masks = [range_mask(col, sample) for col in cols]
        assert masks[10:12] == [12, 12]  # Each mask has both possible values.
        paid, accepted = inspect_box(inputs, gates, cols, masks)
        assert tuple(sample) == accepted
        results.append(paid)
    assert results == [4, 7]
    print(f"Packed checks: identical answers on all 64 inputs, residual costs {results}")
