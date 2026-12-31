"""Finite checks for Can one curve recover the bundle?

The ranks below are over the rationals. A finite list of matrices does
not prove a codimension bound or any of the geometric assertions.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def rank(rows):
    """Row rank by exact elimination.

    >>> rank([[2, 1], [6, 3]])
    1
    """
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i, a in enumerate(v):
            if not a:
                continue
            if i not in basis:
                basis[i] = [x / a for x in v]
                break
            for j in range(i, len(v)):
                v[j] -= a * basis[i][j]
    return len(basis)


def multiplication(columns, degree):
    """Matrix of Lemma 2 in monomial bases.

    A column of the original map is a 5 by 5 coefficient matrix.
    """
    src = list(combinations_with_replacement(range(5), degree - 1))
    tgt = list(combinations_with_replacement(range(5), degree))
    pairs = list(combinations(range(3), 2))
    rows = []
    for left, right in pairs:
        for monomial in tgt:
            row = []
            for i in range(3):
                for a in range(5):
                    for u in src:
                        row.append(sum(
                            (int(i == left) * columns[right][a][h]
                             - int(i == right) * columns[left][a][h])
                            for h in range(5)
                            if tuple(sorted(u + (h,))) == monomial
                        ))
            rows.append(row)
    return rows


def example(diagonal, fixed=False):
    """Use a cyclic shift or a shift fixing the first basis vector.

    >>> example([1, 2, 3, 4, 5])
    (15, 45)
    >>> example([1, 1, 3, 4, 5])
    (14, 45)
    """
    ids = list(range(5))
    perm = [0, 2, 3, 4, 1] if fixed else [1, 2, 3, 4, 0]
    unit = [[int(i == j) for j in ids] for i in ids]
    x = [[diagonal[i] * int(i == j) for j in ids] for i in ids]
    y = [[int(i == perm[j]) for j in ids] for i in ids]
    commutator = [[y[i][j] * (diagonal[i] - diagonal[j])
                   for j in ids] for i in ids]
    ranks = tuple(rank(multiplication([unit, x, y], d)) for d in (1, 2))
    assert ranks[0] == 10 + rank(commutator)
    return ranks


def norm(degree):
    """Coefficients of A squared minus x squared times B squared.

    The index counts pairs of powers of x.

    >>> norm(3)
    [1, -3, 3, -1]
    """
    ans = [0] * (degree + 1)
    for i in range(degree + 1):
        for j in range(i % 2, degree + 1, 2):
            ans[(i + j) // 2] += (-1)**i * comb(degree, i) * comb(degree, j)
    return ans


def main():
    for diag, fixed, expected in (
        ([1, 2, 3, 4, 5], False, (15, 45)),
        ([1, 1, 3, 4, 5], False, (14, 45)),
        ([1, 2, 3, 4, 5], True, (14, 44)),
    ):
        result = example(diag, fixed)
        assert result == expected, result
        print("diagonal", diag, "fixed point", fixed, "ranks", result)

    for degree in range(1, 65):
        assert norm(degree) == [(-1)**i * comb(degree, i)
                                for i in range(degree + 1)]
    print("Binomial norm identity in degrees 1 through 64")

    for b in range(1, 65):
        for m in range(513):
            d = m // b + 1
            assert b * (d - 1) <= m < b * d
            assert m // d < b
            if d > 1:
                assert m // (d - 1) >= b
    print("First failing orders 1 through 64 and jet orders 0 through 512")

    # Coefficients of n^4 and k^2 in N, delta and M.
    degree = (50 * 2646, 616)
    delta = ((5 * comb(5, 3) - comb(5, 4)) * 2646, -616 // 2)
    cutoff = tuple(a + b // 2 for a, b in zip(degree, delta))
    assert delta == (119070, -308)
    assert cutoff == (191835, 462)
    print("N", degree, "delta", delta, "M", cutoff)

    # Euler characteristic of O(-j) on the projective plane.
    coefficients = [(-1)**j * ((2 - j) * (1 - j) // 2) for j in range(6)]
    assert coefficients == [1, 0, 0, -1, 3, -6]
    print("Koszul pushforward", coefficients)


if __name__ == "__main__":
    main()
