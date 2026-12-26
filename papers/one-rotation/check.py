"""Finite checks for When does one rotation suffice? Standard library only.

The table calculation uses reductions of rational reflections. A nonzero
determinant modulo p proves nonvanishing in characteristic zero. The test
matrices live in the complexified orbits of the paper. They do not give
rational cohomology classes at the Fermat point.
"""
from itertools import combinations_with_replacement, product
from math import isqrt
from fractions import Fraction


P = 1000003


def require(condition):
    if not condition:
        raise ArithmeticError("failed certificate")


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def diagonal(entries):
    return [[x if i == j else 0 for j in range(len(entries))]
            for i, x in enumerate(entries)]


def times(a, b, p=0):
    columns = transpose(b)
    require(len(a[0]) == len(b))
    result = [[sum(x*y for x, y in zip(row, col)) for col in columns]
              for row in a]
    if p:
        return [[a % p for a in row] for row in result]
    return result


def scale(a, k):
    return [[k*x for x in row] for row in a]


def blocks(*matrices):
    n = sum(len(a) for a in matrices)
    out = [[0]*n for _ in range(n)]
    start = 0
    for a in matrices:
        for i, row in enumerate(a, start):
            out[i][start:start+len(a)] = row
        start += len(a)
    return out


def arithmetic():
    # The norm of x+y*w for w^2+w+1=0 is x^2-xy+y^2.
    norms = [(a*a-a*b+b*b) % 2 for a, b in product(range(2), repeat=2)]
    require(norms == [0, 1, 1, 1])
    q3 = [[0, -1, -1, -1], [1, 0, -1, 1],
          [1, 1, 0, -1], [1, -1, 1, 0]]
    require(times(transpose(q3), q3) == diagonal([3]*4))
    form = diagonal([1]+[-1]*9)
    b = [[Fraction(3, 2), Fraction(1, 2)],
         [Fraction(1, 2), Fraction(3, 2)]]
    c = [[1, 1], [1, -1]]
    s = blocks(b, c, c, c, c)
    require(times(times(transpose(s), form), s) == scale(form, 2))
    w = [[0, -1], [1, -1]]
    l = [[2, -1], [-1, 2]]
    require(times(times(transpose(w), l), w) == l)
    require(times(w, w) == [[-1, 1], [-1, 0]])
    require(3*3-3+1 == 7)
    return norms


def monomials(d, i):
    """Fermat basis in the lexicographic order of exponent vectors.

    >>> [len(monomials(4, i)) for i in range(5)]
    [1, 4, 10, 16, 19]
    """
    m = {3: 6, 4: 4}[d]
    return [a for a in product(range(d-1), repeat=m) if sum(a) == i]


def reverse_gram(n):
    return diagonal([1]*n)[::-1]


def motion(n, seed):
    """Left multiply by 24 reflections for the antidiagonal form."""
    state = seed
    a = diagonal([1]*n)
    for _ in range(24):
        v = []
        for j in range(n):
            state = (48271*state) % 2147483647
            v.append(state % 101 - 50)
        norm = sum(x*y for x, y in zip(v, reversed(v))) % P
        require(norm)
        t = 2*pow(norm, -1, P) % P
        row = [sum(x*y for x, y in zip(reversed(v), col))*t % P
               for col in transpose(a)]
        a = [[(x-u*y) % P for x, y in zip(r, row)] for u, r in zip(v, a)]
    q = reverse_gram(n)
    require(times(times(transpose(a), q, P), a, P) == q)
    return a


def middle(n, k, sign):
    """A rank k partial isometry between two copies of the middle type."""
    q = reverse_gram(n)
    if n == k:
        proj = diagonal([1]*n)
    elif n == 20 and k == 18:
        proj = diagonal([0]+[1]*18+[0])
    elif n == 19 and k == 18:
        proj = diagonal([1]*9+[0]+[1]*9)
    else:
        raise ValueError((n, k))
    require(times(q, proj) == times(proj, q))
    if sign == -1:
        proj[0], proj[-1] = proj[-1], proj[0]
    a = times(times(motion(n, 17), proj, P), motion(n, 41), P)
    star = times(times(q, transpose(a), P), q, P)
    require(times(times(a, star, P), a, P) == a)
    return times(transpose(a), q, P)


def isotropic(d):
    """Small-rank limit with isotropic row and column spaces.

    >>> isotropic(3)
    (3, [(90, 297515)])
    >>> isotropic(4)
    (4, [(64, 610600), (100, 453319)])
    """
    n = len(monomials(d, d))
    k = d
    q = reverse_gram(n)
    proj = diagonal([1]*k+[0]*(n-k))
    a = times(times(motion(n, 17), proj, P), motion(n, 41), P)
    c = times(transpose(a), q, P)
    zero = diagonal([0]*n)
    require(eliminate(c)[0] == k)
    for x in (c, transpose(c)):
        require(times(times(x, q, P), transpose(x), P) == zero)
    result = []
    for i in range(1, d//2+1):
        m = flat(d, i, c)
        r, delta = eliminate(m)
        require(r == len(m) and delta)
        result.append((r, delta))
    return k, result


def flat(d, i, c):
    """Mixed block with row degrees (i,d-i), column degrees (d-i,i)."""
    index = {x: j for j, x in enumerate(monomials(d, d))}
    left, right = monomials(d, i), monomials(d, d-i)
    product_index = {(x, y): index.get(tuple(a+b for a, b in zip(x, y)))
                     for x in left for y in right}
    out = []
    for x, y in product(left, right):
        row = []
        for u, v in product(right, left):
            r, s = product_index[x, u], product_index[v, y]
            row.append(0 if r is None or s is None else c[r][s])
        out.append(row)
    return out


def eliminate(a):
    """Return rank and determinant of a square matrix modulo P.

    >>> eliminate([[0, 3], [1, 2]])
    (2, 1000000)
    """
    a = [row.copy() for row in a]
    n = len(a)
    r, det = 0, 1
    for j in range(n):
        pos = next((i for i in range(r, n) if a[i][j] % P), None)
        if pos is None:
            continue
        if pos != r:
            a[r], a[pos] = a[pos], a[r]
            det = -det
        det = det*a[r][j] % P
        z = pow(a[r][j], -1, P)
        for i in range(r+1, n):
            factor = a[i][j]*z % P
            if factor:
                a[i] = [(x-factor*y) % P for x, y in zip(a[i], a[r])]
        r += 1
    return r, det if r == n else 0


def certificate(d, k, sign=1):
    """Check all blocks with the common multiplier normalised to one."""
    n = len(monomials(d, d))
    c = middle(n, k, sign)
    require(eliminate(c)[0] == k)
    pure = blocks(scale(reverse_gram(n), -1), scale(reverse_gram(n), -1))
    for i, row in enumerate(c):
        for j, x in enumerate(row):
            pure[i][j+n] = pure[j+n][i] = x
    rank = eliminate(pure)[0]
    require(rank == 2*n-k)
    dets = []
    for i in range(1, d//2+1):
        m = flat(d, i, c)
        r, delta = eliminate(m)
        require(r == len(m) and delta)
        dets.append((r, delta))
        rank += r if i*2 == d else 2*r
    require(rank == {3: 220, 4: 266}[d]-k)
    return 2*n-k, dets, rank


def weights(j, variables=20):
    """Check all monomials of degree at most four in the sampling rule.

    >>> weights(5)
    (10626, 5)
    """
    if j < 5:
        raise ValueError("use j >= 5")
    powers = [0]+[j**i for i in range(1, variables+1)]
    values = sorted(sum(t) for t in combinations_with_replacement(powers, 4))
    return len(values), min(b-a for a, b in zip(values, values[1:]))


def cayley():
    """Check the closed lift at a rational test vector with q(q,q)=3."""
    gram = diagonal([1, 3]+[-1]*20)
    w = [Fraction(i, 1000) for i in range(1, 21)]
    x = diagonal([0]*22)
    for i, t in enumerate(w, 2):
        x[i][0] = x[0][i] = t
    require(times(gram, x) == scale(times(transpose(x), gram), -1))
    u = -sum(t*t for t in w)
    # Pair of columns for the real and imaginary coefficients.
    lift = [[1-u, 0], [0, 1+u]]+[[2*t, 0] for t in w]
    line = [[1+u, 0], [0, 1+u]]+[[0, 0]]*20
    plus = [[int(i == j)+x[i][j] for j in range(22)] for i in range(22)]
    minus = [[int(i == j)-x[i][j] for j in range(22)] for i in range(22)]
    require(times(minus, lift) == times(plus, line))
    require(times(transpose(lift), times(gram, lift)) ==
            scale(diagonal([1, 3]), (1+u)**2))


if __name__ == "__main__":
    require(all(P % i for i in range(2, isqrt(P)+1)))
    print("Norm residues at 2", arithmetic())
    print("Order three, factor 3 and multiplier 2 matrices verified")
    print("Prime", P)
    print("d | isotropic rank, (mixed size, determinant)")
    for d in (3, 4):
        print(d, "|", isotropic(d))
    print("d k sign | pure rank | (mixed size, determinant) | total rank")
    for d, k, s in [(3, 18, 1), (4, 18, 1), (3, 20, 1), (3, 20, -1)]:
        pure_rank, determinants, total = certificate(d, k, s)
        print(d, k, s, "|", pure_rank, "|", determinants, "|", total)
    cayley()
    for j in [5, 6, 10, 100]:
        count, gap = weights(j)
        require((count, gap) == (10626, j))
        print("Chart verified, sample", j, "monomials", count, "minimum gap", gap)
