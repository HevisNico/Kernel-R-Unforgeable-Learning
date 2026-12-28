"""Third order test for a cubic over F_101. Run with Python 3 and NumPy.

The unknowns are the coefficients of q on the ten square-free quadratic
monomials. Every calculation, including both rank tests, uses integers.
"""

from itertools import combinations, combinations_with_replacement
import numpy as np


P = 101
PAIRS = list(combinations(range(5), 2))
TRIPLES = list(combinations(range(5), 3))
CUBIC = {(i, i, i): 1 for i in range(5)}
CUBIC.update(zip(TRIPLES, (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)))


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def monomials(n, d):
    return list(combinations_with_replacement(range(n), d))


def product(a, b):
    return tuple(sorted(a+b))


def echelon(matrix):
    """Row reduction mod P, storing each pivot row at its pivot index."""
    n, m = matrix.shape
    # In a batch each step subtracts at most (P-1)^2 per entry.
    require((P-1) + m*(P-1)**2 < 2**31)
    rows = np.zeros((m, m), dtype=np.int32)
    for start in range(0, n, 128):
        block = (matrix[start:start+128] % P).astype(np.int32)
        for j in range(m):
            if not rows[j, j]:
                nz = np.flatnonzero(block[:, j] % P)
                if not nz.size:
                    continue
                pivot = block[nz[0], j:] % P
                rows[j, j:] = pivot * pow(int(pivot[0]), -1, P) % P
            block[:, j:] -= (block[:, j, None] % P) * rows[j, j:]
    return rows.astype(np.int64)


def pivots(rows):
    return np.flatnonzero(rows.diagonal())


def jacobian(d):
    """Columns are x^a times the partials, ordered first by partial."""
    terms = monomials(5, d-2)
    index = {x: j for j, x in enumerate(monomials(5, d))}
    matrix = np.zeros((len(index), 5*len(terms)), dtype=np.int64)
    for x, coefficient in CUBIC.items():
        for j, i in enumerate(x):
            derivative = x[:j]+x[j+1:]
            for k, term in enumerate(terms):
                matrix[index[product(derivative, term)], i*len(terms)+k] += coefficient
    return matrix


def division():
    """Decompose a quartic into sum f_i a_i plus five residual monomials."""
    jac = jacobian(4)
    eye = np.eye(70, dtype=np.int64)
    cols = pivots(echelon(np.hstack((jac, eye))))
    require(len(cols) == 70 and list(cols[65:]) == list(range(75, 80)))
    basis = np.hstack((jac[:, cols[:65]], eye[:, :5]))
    rows = echelon(np.hstack((basis, eye)))[:70]
    for j in reversed(range(70)):
        rows[:j] = (rows[:j] - rows[:j, j, None]*rows[j]) % P
    inverse = rows[:, 70:]
    require(np.array_equal(basis @ inverse % P, eye))
    answer = np.zeros((80, 70), dtype=np.int64)
    answer[cols] = inverse
    return answer


def equations():
    """Rows of the two matrices give [q^2] and the five [q a_i]."""
    split = division()
    quartics = {x: j for j, x in enumerate(monomials(5, 4))}
    terms = monomials(10, 2)
    square = np.column_stack([
        (1+(i != j))*split[:, quartics[product(PAIRS[i], PAIRS[j])]]
        for i, j in terms
    ]) % P

    index = {x: j for j, x in enumerate(monomials(10, 3))}
    tests = np.zeros((25, len(index)), dtype=np.int64)
    for k, pair in enumerate(PAIRS):
        multiply = np.column_stack([
            split[75:, quartics[product(pair, x)]] for x in monomials(5, 2)
        ])
        cols = [index[product((k,), term)] for term in terms]
        for i in range(5):
            tests[5*i:5*i+5, cols] += multiply @ square[15*i:15*i+15]
    return square[75:], tests % P


def macaulay(d, generators):
    index = {x: j for j, x in enumerate(monomials(10, d))}
    blocks = []
    for e, matrix in generators:
        terms = monomials(10, e)
        for term in monomials(10, d-e):
            block = np.zeros((len(matrix), len(index)), dtype=np.int64)
            block[:, [index[product(term, x)] for x in terms]] = matrix
            blocks.append(block)
    return np.vstack(blocks)


def kernel(matrix):
    """Basis of the annihilator of the row space, stored in columns."""
    rows = echelon(matrix)
    free = np.flatnonzero(rows.diagonal() == 0)
    answer = np.zeros((len(rows), len(free)), dtype=np.int64)
    answer[free] = np.eye(len(free), dtype=np.int64)
    for j in reversed(pivots(rows)):
        answer[j] = -(rows[j, j+1:] @ answer[j+1:]) % P
    require(not np.any(matrix @ answer % P))
    return answer


def next_degree(d, basis):
    """A functional killing the ideal in degree d+1 restricts, after
    multiplication by each variable, to a column combination of basis.
    Equate the values for all factorizations of each degree d+1 monomial.
    """
    index = {x: j for j, x in enumerate(monomials(10, d))}
    rows = []
    for word in monomials(10, d+1):
        for i in sorted(set(word)-{word[0]}):
            rest = list(word)
            rest.remove(i)
            row = np.zeros((10, basis.shape[1]), dtype=np.int64)
            row[word[0]] = basis[index[word[1:]]]
            row[i] = -basis[index[tuple(rest)]]
            rows.append(row.ravel())
    return np.array(rows)


def compare_cube(quadrics, cubics):
    """Independently project the full cube into S_6 / (J^2)_6."""
    from itertools import product as cartesian
    index = {x: j for j, x in enumerate(monomials(5, 6))}
    partials = jacobian(2)
    terms = monomials(5, 2)
    products = []
    for i, j in monomials(5, 2):
        for x in terms:
            vector = np.zeros(len(index), dtype=np.int64)
            for k, s in enumerate(terms):
                for l, t in enumerate(terms):
                    vector[index[product(x, s+t)]] += partials[k, i]*partials[l, j]
            products.append(vector)
    dual = kernel(np.array(products))
    require(dual.shape == (210, 25))
    cols = {x: j for j, x in enumerate(monomials(10, 3))}
    direct = np.zeros((25, len(cols)), dtype=np.int64)
    for i, j, k in cartesian(range(10), repeat=3):
        x = tuple(sorted(PAIRS[i]+PAIRS[j]+PAIRS[k]))
        direct[:, cols[tuple(sorted((i, j, k)))]] += dual[index[x]]
    multiples = macaulay(3, [(2, quadrics)])
    spaces = [np.vstack((multiples, group)) for group in
              (cubics, direct, np.vstack((cubics, direct)))]
    ranks = [len(pivots(echelon(matrix))) for matrix in spaces]
    require(len(set(ranks)) == 1 and len(pivots(echelon(direct))) == 25)
    print("Direct cube, ranks with quadratic multiples", *ranks)


def main():
    smooth = len(pivots(echelon(jacobian(6))))
    require(smooth == 210)
    print("Jacobian rank in degree six", smooth)
    quadrics, cubics = equations()
    require(len(pivots(echelon(quadrics))) == 5)
    require(len(pivots(echelon(cubics))) == 25)
    print("Equations", len(quadrics), len(cubics))
    compare_cube(quadrics, cubics)
    five = macaulay(5, [(2, quadrics), (3, cubics)])
    basis = kernel(five)
    require(five.shape == (2475, 2002) and basis.shape == (2002, 17))
    print("Degree five, shape and rank", five.shape, five.shape[1]-basis.shape[1])
    six = next_degree(5, basis)
    rank = len(pivots(echelon(six)))
    require(six.shape == (15015, 170) and rank == 170)
    print("Degree six compatibility, shape and rank", six.shape, rank)
    print("Quotient dimension in degree six", six.shape[1]-rank)


if __name__ == "__main__":
    main()
