"""Quadratic period pairing on a split cubic sixfold, through order six.

>>> RHO
454
>>> first, second = arc()
>>> first[1], first[4], first[6]
((0, 454, 908, 353), (0, 178, 823, 253), (445, 0, 0, 0))
>>> matrices = pairing(first, second)
>>> tuple(rank(toeplitz(matrices, j)) for j in range(7))
(6, 14, 26, 40, 62, 84, 112)
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt


PRIME = 1009
ZETA = 374
RHO = (2-ZETA)*pow(3+ZETA, -1, PRIME) % PRIME
ORDER = 6
ZERO = (0, 0, 0, 0)
DIRECTION = (1, 2, 3)


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def add(a, b):
    return tuple(i+j for i, j in zip(a, b))


def expansion(series, sign):
    """Expand exp(-sign*delta/3) as a book-keeping device for pole reduction.

    Variables are (z, x0, x1, x2) or (u, y0, y1, y2). Entry i in each
    row of series multiplies the square-free cubic omitting variable i.
    In particular the first coefficient is -lambda, including its sign.
    Keys are (order in t, four exponents).
    """
    result = {(0, ZERO): 1}
    for k in range(1, ORDER+1):
        for i, coefficient in enumerate(series[k]):
            if not coefficient:
                continue
            monomial = tuple(int(j != i) for j in range(4))
            updated = defaultdict(int)
            for (degree, word), value in result.items():
                for power in range((ORDER-degree)//k+1):
                    key = (degree+k*power, word)
                    updated[key] = (updated[key]+value) % PRIME
                    word = add(word, monomial)
                    value *= -sign*coefficient*pow(3*(power+1), -1, PRIME)
                    value %= PRIME
            result = updated
    return result


def reduce_word(word, sign):
    """Remove each cube with weight epsilon*(exponent-2)."""
    weight = 1
    rest = []
    for exponent, epsilon in zip(word, (sign, -sign, -sign, -sign)):
        while exponent >= 3:
            weight = weight*epsilon*(exponent-2) % PRIME
            exponent -= 3
        if exponent == 2:
            return 0, ZERO
        rest.append(exponent)
    return weight, tuple(rest)


def line(series):
    """Five coordinates of the cyclic threefold period line.

    The numerator xi is unchanged throughout. A monomial in the four
    other variables ends in degree zero or three. For initial pole a
    and final pole b the factor omitted in expansion is
    3**(b-a)*(b-1)!/(a-1)!. Here a=2, so the four degree-three
    coordinates have a common factor six which cancels in comparison.
    """
    rows = [[0]*5 for _ in range(ORDER+1)]
    for (degree, word), value in expansion(series, 1).items():
        weight, rest = reduce_word(word, 1)
        if weight:
            require(sum(rest) in (0, 3))
            j = 0 if rest == ZERO else 1+rest.index(0)
            rows[degree][j] = (rows[degree][j]+weight*value) % PRIME
    return rows


def error(left, right, degree):
    """Cross multiply the first coordinates to compare the two lines."""
    row = []
    for j, scale in enumerate((1, RHO, RHO, RHO), start=1):
        value = sum(left[k][j]*right[degree-k][0]
                    - scale*right[k][j]*left[degree-k][0]
                    for k in range(degree+1))
        row.append(value % PRIME)
    return tuple(row)


def arc():
    require(all(PRIME % k for k in range(2, isqrt(PRIME)+1)))
    require((ZETA**2+ZETA+1) % PRIME == 0 and RHO == 454)
    first, second = [ZERO]*(ORDER+1), [ZERO]*(ORDER+1)
    second[1] = (0,)+DIRECTION
    right = line(second)
    for k in range(1, ORDER+1):
        # The linear part of each rescaled coordinate is -1/3.
        first[k] = tuple(3*x % PRIME for x in error(line(first), right, k))
    left = line(first)
    require(all(error(left, right, k) == ZERO for k in range(ORDER+1)))
    return first, second


def block(series, sign):
    terms = expansion(series, sign)

    @lru_cache(None)
    def reduced(word):
        result = defaultdict(int)
        for (k, monomial), coefficient in terms.items():
            weight, rest = reduce_word(add(word, monomial), sign)
            if weight:
                result[k, rest] = (result[k, rest]+weight*coefficient) % PRIME
        return result

    return reduced


def pairing(first, second):
    """Order coefficients of the 28 by 28 pairing in square-free quadrics."""
    x = block(first, -1)
    y = block(second, 1)

    @lru_cache(None)
    def functional(word):
        # At Fermat the two reduced words must be complementary.
        # After division by s the coefficient is 1 for z and rho for u.
        left, right = x(word[:4]), y(word[4:])
        values = [0]*(ORDER+1)
        for (k, rest), coefficient in left.items():
            dual = tuple(1-i for i in rest)
            weight = 1 if rest[0] else RHO
            for j in range(ORDER-k+1):
                values[k+j] += weight*coefficient*right.get((j, dual), 0)
        return tuple(v % PRIME for v in values)

    # Pole three to four has an omitted factor nine. These eight
    # comparisons must vanish independently of the quadratic rank.
    for i in range(8):
        require(not any(functional(tuple(int(i == j) for j in range(8)))))

    # Pole four to four has no omitted factor.
    basis = [tuple(int(i in pair) for i in range(8))
             for pair in combinations(range(8), 2)]
    return [[[functional(add(a, b))[k] for b in basis] for a in basis]
            for k in range(ORDER+1)]


def toeplitz(matrices, order):
    """Multiplication by the series modulo t**(order+1)."""
    n = len(matrices[0])
    rows = []
    for i in range(order+1):
        for row in range(n):
            entries = []
            for j in range(i+1):
                entries.extend(matrices[i-j][row])
            rows.append(entries+[0]*(n*(order-i)))
    return rows


def rank(rows):
    """Row reduction in the prime field. Consumes the supplied rows."""
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        scale = pow(rows[r][j], -1, PRIME)
        top = [a*scale % PRIME for a in rows[r][j:]]
        for row in rows[r+1:]:
            if row[j]:
                row[j:] = [(a-row[j]*b) % PRIME for a, b in zip(row[j:], top)]
        r += 1
    return r


def main():
    first, second = arc()
    matrices = pairing(first, second)
    ranks = tuple(rank(toeplitz(matrices, j)) for j in range(ORDER+1))
    increments = tuple(a-b for a, b in zip(ranks, (0,)+ranks))
    require(ranks == (6, 14, 26, 40, 62, 84, 112))
    require(increments[-1] == 28)
    print("Prime, cube root and ratio", PRIME, ZETA, RHO)
    print("Direction", DIRECTION)
    print("Nonzero rows of the first equation",
          tuple((k, row) for k, row in enumerate(first) if row != ZERO))
    print("Pole-three comparisons vanishing through order six", 8)
    print("Block ranks", ranks)
    print("Successive increments", increments)


if __name__ == "__main__":
    main()
