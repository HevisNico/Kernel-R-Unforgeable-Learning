"""Verify the box construction and the distinction between probes and gates."""

from itertools import product

from pairs import group_table


def commutator(r):
    # Signed letters are only used to manufacture specific histories.
    word = [1]
    for j in range(2, r + 1):
        word = word + [j] + [-x for x in reversed(word)] + [-j]
    return word


def check_boxes(b, r):
    mul, num = group_table()
    inv = [row.index(0) for row in mul]
    a = num[(1, 0, 3, 2, 4)]
    g = num[(1, 2, 0, 3, 4)]
    word = commutator(r)
    slots = [abs(x) - 1 for x in word]
    assert len(slots) == 3 * 2**(r - 1) - 2
    cells = list(product(range(b), repeat=r))
    # Every occurrence has its own hidden variable, even at a negative letter.
    rows = [tuple(j * b + cell[axis] for j, axis in enumerate(slots)) for cell in cells]
    assert len({frozenset(row) for row in rows}) == len(cells)

    def evaluate(z, row):
        value = 0
        for i in row:
            value = mul[value][z[i]]
        return value

    value = None
    tests = 0
    for box in product(range(1 << b), repeat=r):
        z = []
        for j, axis in enumerate(slots):
            active = a if axis == 0 else g
            if word[j] < 0:
                active = inv[active]
            z.extend(active if box[axis] >> i & 1 else 0 for i in range(b))
        for cell, row in zip(cells, rows):
            y = evaluate(z, row)
            if all(side >> i & 1 for side, i in zip(box, cell)):
                if value is None:
                    value = y
                assert y == value != 0
            else:
                assert y == 0
        tests += 1
    assert mul[value][value] == 0
    central = [x for x in range(60) if mul[x][value] == mul[value][x]]
    assert len(central) == 4 and all(mul[x][y] == mul[y][x] for x, y in product(central, repeat=2))
    print(f"A5 grid b={b}, r={r}: {tests} boxes, {len(rows)} distinct supports,"
          f" {len(word) * b} hidden letters")


def check_probes():
    # Test the line lower bound against all box differences from the identity.
    b = 3
    boxes = []
    for x, y in product(range(1 << b), repeat=2):
        boxes.append(sum(1 << (b * i + j) for i, j in product(range(b), repeat=2)
                         if (x >> i) & (y >> j) & 1))
    costs = []
    for distance in range(1, b + 1):
        required = [box for box in boxes if box.bit_count() >= distance]
        optimum = min(mask.bit_count() for mask in range(1 << (b * b))
                      if all(mask & box for box in required))
        assert optimum >= b * (b - distance + 1)
        costs.append(optimum)
    print(f"3 by 3: minimum probes against boxes alone for distances 1,2,3: {costs}")


def check_slices():
    # Instantiate the fixed-template argument on a binary two-axis product.
    b = 3
    cube = list(product(range(2), repeat=b))
    image = {tuple(tuple(a ^ c for c in y) for a in x) for x, y in product(cube, repeat=2)}
    for rows in product(cube, repeat=b):
        row_types = list(dict.fromkeys(rows))
        col_types = list(dict.fromkeys(zip(*rows)))
        reduced = tuple(tuple(row[list(zip(*rows)).index(column)] for column in col_types)
                        for row in row_types)
        fits = len(row_types) <= 2 and len(col_types) <= 2 and any(
            reduced == tuple(tuple(a ^ c for c in y) for a in x)
            for x in product(range(2), repeat=len(row_types))
            for y in product(range(2), repeat=len(col_types)))
        assert fits == (rows in image)
    print(f"Binary grid: slice test agrees on all 512 arrays, {len(image)} in the image")


def check_grid():
    check_boxes(4, 3)
    check_boxes(3, 4)
    check_probes()
    check_slices()
