"""Small independent checks for increments 31 and 32 and the seed lower bound."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import numpy as np


def support():
    # The 11 square-free monomials of degree at most two on four binary slots.
    monomials = [sum(1 << x for x in range(16) if x & m == m)
                 for m in range(16) if m.bit_count() <= 2]
    values = {0}
    for mono in monomials:
        values |= {v ^ mono for v in values}
    assert len(values) == 2048
    assert min(v.bit_count() for v in values if v) == 4
    print("Nonzero binary quadratics", len(values) - 1, "minimum support 4")


def a5_table():
    group = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0]
    index = {p: i for i, p in enumerate(group)}
    assert len(group) == 60
    return np.array([[index[tuple(p[i] for i in r)] for r in group] for p in group])


def mixed_swap(table):
    # Compute M^k in the integral group algebra of G x G, scaled by q^k.
    # M is symmetric and either one-factor marginal is uniform for k >= 1.
    # Subtracting the trivial projection leaves only the V x V sector.
    q = len(table)
    inverse = (table == 0).argmax(axis=1)
    counts = np.zeros((q, q), dtype=np.int64)
    counts[0, 0] = 1
    powers = {}
    for k in range(1, 9):
        counts = sum(counts[np.ix_(table[inverse[g]], table[g])] for g in range(q))
        assert counts.sum() == q ** k
        if k % 2 == 0:
            powers[k] = (counts.astype(object) - q ** (k - 2)) * q ** (8 - k)
    # P(X) = X^2 (16 X^2 - 1) (25 X^2 - 1).
    # All arrays below share denominator q^8. P(M) is nonzero and
    # (9 M^2 - 1) P(M) vanishes, forcing norm exactly 1/3.
    p = 400 * powers[6] - 41 * powers[4] + powers[2]
    m2p = 400 * powers[8] - 41 * powers[6] + powers[4]
    assert np.any(p != 0) and np.all(9 * m2p == p)
    eta = Fraction(2, 3)
    assert 4 * 59**6 * eta**66 <= Fraction(1, 2) < 4 * 59**6 * eta**65
    print("A5 mixed swap norm 1/3, first sufficient chain length 66")


def peeling(table):
    # Positions 0..5 are granted. A chain of three rows on the outside
    # vertices has at least two private vertices in every nonempty subfamily.
    rows = [(6, 0, 7, 1, 2, 8, 3, 4, 5),
            (0, 8, 1, 9, 2, 3, 10, 4, 5),
            (10, 0, 1, 11, 2, 3, 4, 12, 5)]
    outside = range(6, 13)
    for count in range(1, 4):
        for family in combinations(rows, count):
            uses = Counter(i for row in family for i in row if i in outside)
            assert sum(v == 1 for v in uses.values()) >= 2
    inverse = (table == 0).argmax(axis=1)
    rng = np.random.default_rng(20261212)

    def evaluate(row, z):
        x = 0
        for position in row:
            x = table[x, z[position]]
        return x

    trials = 0
    for target in outside:
        pending, stack = rows.copy(), []
        while pending:
            uses = Counter(i for row in pending for i in row if i in outside)
            pivot = next(i for i, v in uses.items() if v == 1 and i != target)
            row = next(r for r in pending if pivot in r)
            pending.remove(row)
            stack.append((row, pivot))
        for _ in range(8):
            values = rng.integers(60, size=13)
            prescribed = [evaluate(row, values) for row in rows]
            for letter in range(60):
                z = values.copy()
                z[target] = letter
                for row, pivot in reversed(stack):
                    j = row.index(pivot)
                    left = evaluate(row[:j], z)
                    right = evaluate(row[j+1:], z)
                    y = prescribed[rows.index(row)]
                    z[pivot] = table[table[inverse[left], y], inverse[right]]
                assert z[target] == letter and np.array_equal(z[:6], values[:6])
                assert [evaluate(row, z) for row in rows] == prescribed
                trials += 1
    assert trials == 3360
    print("Reverse peeling assignments", trials)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run these checks.")
    support()
    group_table = a5_table()
    mixed_swap(group_table)
    peeling(group_table)
