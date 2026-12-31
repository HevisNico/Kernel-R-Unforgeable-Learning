"""Exact examples for Can six sections carry the trace? Python 3.10+."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random


def require(condition):
    if not condition:
        raise ArithmeticError("Identity failed")


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * a * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]))


def minors():
    """The last four columns supply the pair.

    >>> minors()
    80
    """
    generator = Random(2512)
    for _ in range(80):
        m = [[generator.randrange(-8, 9) for _ in range(7)] for _ in range(5)]
        a, b, c, d, e, f = [
            det([r[:3] + [r[i], r[j]] for r in m])
            for i, j in combinations(range(3, 7), 2)
        ]
        require(a*f - b*e + c*d == 0)
    return 80


def rescaling():
    """Pointwise scaling of the column and its four derivatives.

    >>> rescaling()
    80
    """
    generator = Random(2601)
    for _ in range(80):
        r = generator.randrange(-6, 7)
        dr = [0] + [generator.randrange(-8, 9) for _ in range(4)]
        m = [[generator.randrange(-8, 9) for _ in range(5)] for _ in range(5)]
        scaled = [[r*u + row[0]*v for u, v in zip(row, dr)] for row in m]
        require(det(scaled) == r**5 * det(m))
    return 80


def nodes(n, k):
    """Expand c2 squared minus c1 times c3, with H*T = 0.

    >>> nodes(1, 0), nodes(1, 3) - nodes(1, 0)
    (132300, 5544)
    """
    volume = comb(4, 2) * 21**2
    tensor_square = 2**2 * 22 * 7
    first = comb(5, 1)*n
    second = comb(5, 2)*n**2
    third = comb(5, 3)*n**3
    count = (second**2 - first*third)*volume + k**2*tensor_square
    require(count == 132300*n**4 + 616*k**2)
    return count


def binomial(order):
    """Check all terms after setting q = 1 in the homogeneous identity.

    >>> binomial(4)
    ([1, 10, 5], [5, 10, 1])
    """
    power = order + 1
    row = [comb(power, i) for i in range(power+1)]
    even, odd = row[::2], row[1::2]
    result = [0] * len(row)
    for shift, values in enumerate((even, odd)):
        for i, u in enumerate(values):
            for j, v in enumerate(values):
                result[i+j+shift] += (-1)**shift * u*v
    require(result == [(-1)**i * u for i, u in enumerate(row)])
    require(sum(even) == sum(odd) == 2**order)
    return even, odd


def matrix(entry):
    return tuple(tuple(entry(i, j) for j in range(6)) for i in range(6))


def transpose(a):
    return tuple(zip(*a))


def times(*factors):
    out = identity
    for a in factors:
        columns = transpose(a)
        out = tuple(tuple(sum(x*y for x, y in zip(row, col))
                          for col in columns) for row in out)
    return out


def plus(*terms):
    return matrix(lambda i, j: sum(c*a[i][j] for c, a in terms))


def integral(a):
    return all(x.denominator == 1 for row in a for x in row)


def block(i, j, entries):
    return matrix(lambda r, s: entries[r % 2][s % 2]
                  if (r//2, s//2) == (i, j) else 0)


identity = matrix(lambda i, j: int(i == j))
zero = matrix(lambda i, j: 0)
gram = ((2, -1), (-1, 2))
form = plus((1, block(0, 1, gram)), (1, block(1, 0, gram)), (-1, block(2, 2, gram)))
turn = plus(*[(1, block(i, i, ((0, -1), (1, -1)))) for i in range(3)])
n = matrix(lambda i, j: (i == 4)*form[0][j] - (i == 0)*form[4][j])
square = times(n, n)


def motion(s):
    return plus((1, identity), (6*s, n), (18*s*s, square))


def scale(u):
    return matrix(lambda i, j: (u, Q(1, u), 1)[i//2] if i == j else 0)


def shear(upper, b):
    # Multiplication by 1+2*omega, with square -3.
    delta = ((1, -2), (2, -1))
    direction = block(0, 1, delta) if upper else block(1, 0, delta)
    return plus((1, identity), (b if upper else -Q(b, 3), direction))


def factors(u, lift=lambda x: x):
    return times(*(shear(i % 2 == 0, lift(x))
                   for i, x in enumerate((u-1, 1, Q(1, u)-1, -u))))


def conjugation():
    """Check the three rational weights.

    >>> conjugation()
    (0, 1, 2)
    """
    require(times(n, square) == zero)
    require(times(n, turn, n) == plus((-Q(1, 2), square)))
    require(plus((1, times(transpose(n), form)), (1, times(form, n))) == zero)
    similarity = plus((3, identity), (1, turn))
    require(times(transpose(similarity), form, similarity) == plus((7, form)))
    linear = plus((6, times(n, turn)), (-6, times(turn, n)))
    quadratic = matrix(lambda i, j: 36*((i == 1)*form[0][j] - (i == 0)*form[1][j]))
    require(quadratic != zero and linear != zero)
    for s in (Q(-3, 5), Q(1, 7), Q(2), Q(5, 6), Q(3, 2)):
        r = motion(s)
        require(times(transpose(r), form, r) == form)
        require(times(r, turn, motion(-s)) ==
                plus((1, turn), (s, linear), (s*s, quadratic)))
        d = scale(s)
        require(factors(s) == d)
        for k, a in enumerate((turn, linear, quadratic)):
            require(times(d, a, scale(1/s)) == plus((s**k, a)))
    return 0, 1, 2


def unitary(a, b, t):
    """Use x = (a + b*omega) f in the motion on page 18."""
    def mult(u, v):
        return ((u, -v), (v, u-v))

    half_norm = Q(a*a-a*b+b*b, 2)
    return plus((1, identity), (1, block(2, 0, mult(a, b))),
                (1, block(1, 0, mult(half_norm+t, 2*t))),
                (1, block(1, 2, mult(a-b, -b))))


def grid(p, denominator):
    """Check (13) with two parameters for x and one for the centre.

    >>> grid(101, 3)
    4
    """
    exponent = 4
    require(denominator**exponent <= p < (denominator+1)**exponent)
    q = denominator**3
    modulus = p**4

    def lift(x):
        y = Q(x, 9)
        return 9 * (y.numerator*pow(y.denominator, -1, modulus) % modulus)

    # Scale the coordinates by 6 so all nonconstant terms vanish modulo 3.
    params = [Q(6*i, denominator) for i in (1, -3, 5)]
    h = unitary(*params)
    inv = unitary(*(-b for b in params))
    h0 = unitary(*(6*lift(b/6) for b in params))
    d0 = factors(q, lift)
    require(times(h, inv) == identity)
    require(times(transpose(h), form, h) == form and times(h, turn) == times(turn, h))
    for k, a in enumerate((h, times(h, n, inv), times(h, square, inv)), start=2):
        require(integral(plus((denominator**k, a))))
    moved = times(h, motion(Q(q, p)), inv)
    require(integral(plus((Q(p*p, 3), moved), (-Q(p*p, 3), identity))))
    target = times(h, scale(q))
    require(times(moved, target, motion(Q(-1, p))) == target)
    gamma = times(moved, h0, d0, motion(Q(-1, p)))
    require(times(transpose(gamma), form, gamma) == form)
    require(integral(plus((Q(1, 3), gamma), (-Q(1, 3), identity))))
    require(times(gamma, motion(Q(1, p))) == times(moved, h0, d0))
    return exponent


if __name__ == "__main__":
    print("Pluecker identities on five by seven matrices", minors())
    print("Four-form scaling identities", rescaling())
    for twist in range(1, 25):
        for coefficient in range(-9, 10):
            nodes(twist, coefficient)
    print("Node polynomial, excess for coefficient 3", nodes(1, 3) - nodes(1, 0))
    for m in range(64):
        binomial(m)
    print("Binomial identities and both central factors, powers 1 through 64")
    print("Conjugation weights", conjugation())
    for prime, step in ((101, 3), (659, 5), (10007, 10), (65537, 16)):
        print("Integral marking in dimension six, mesh denominator", step,
              "and exponent", grid(prime, step))
