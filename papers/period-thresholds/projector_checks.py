"""Finite checks for the averaging projector on cyclic hypersurfaces.

Uses only the Python standard library. The models are Fermat when r divides
n+1 and x0^(d-1) x1 + sum_{i>0} xi^d for the remaining reflections. These
checks concern graded rings and counts. They do not compute any periods.

>>> check(2, 2)
(22, 0, 4, 16, 32, 19)
>>> check(2, 3)
(45, 6, 10, 33, 84, 42)
>>> check(3, 4)
(294, 30, 35, 256, 1800, 290)
"""

from math import comb


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def bounded(variables, cap):
    """Polynomial (1 + z + ... + z^cap)^variables, coefficients low first."""
    counts = [1]
    for _ in range(variables):
        out = [0] * (len(counts) + cap)
        for t, count in enumerate(counts):
            for a in range(cap + 1):
                out[t + a] += count
        counts = out
    return counts


def koszul(n, d, r):
    """Equivariant Hilbert series in the character ring with w^r = 1.

    The n+1 partials other than F_0 have trivial character. The last factor
    is (1 - w^(-1) z^(d-1)) / (1 - w z) since F_0 has character -1.
    """
    top = (n + 2) * (d - 2)
    rows = [[0] * r for _ in range(top + 2)]
    for i, count in enumerate(bounded(n + 1, d - 2)):
        rows[i][0] += count
        rows[i + d - 1][-1] -= count
    for t in range(1, len(rows)):
        for a in range(r):
            rows[t][a] += rows[t - 1][a - 1]
    require(not any(rows.pop()), 'vanishing above the socle')
    return rows


def normal(a, b, d, loop):
    """Reduce x0^a x1^b, ignoring nonzero scalar factors.

    For the non-Fermat model use x0^(d-1) = -d x1^(d-1),
    x0^(d-2) x1 = 0 and their consequence x1^d = 0. None of the
    remaining variables occur in these relations.
    """
    if loop:
        copies, a = divmod(a, d - 1)
        b += copies * (d - 1)
        if b >= d or (a == d - 2 and b):
            return None
    elif a >= d - 1 or b >= d - 1:
        return None
    return a, b


def check(n, r):
    """Return N, excess, top form dimension, codimension, cycle rank, threshold."""
    require(n >= 2 and r >= 2 and ((n + 1) % r == 0 or r == 2), 'parameters')
    d = n + 1 + r
    loop = d % r != 0
    hilbert = koszul(n, d, r)
    table = [[0] * r for _ in hilbert]
    tail = bounded(n, d - 2)

    # A triple (a,b,t) represents every allowed monomial in x2,...,x_{n+1}
    # of degree t, times x0^a x1^b. All multiplications below preserve
    # the tail monomial itself. Equal outputs represent identical blocks.
    source, kernel, image = set(), set(), set()
    for a in range(d - 1):
        for b in range(d):
            if normal(a, b, d, loop) != (a, b):
                continue
            for t, count in enumerate(tail):
                table[a + b + t][a % r] += count
            t = d - a - b
            if a % r and 0 <= t < len(tail):
                source.add((a, b, t))
                y = normal(a + r - 1, b, d, loop)
                if y is None:
                    kernel.add((a, b, t))
                else:
                    image.add((*y, t))

    def dimension(blocks):
        return sum(tail[t] for _, _, t in blocks)

    require(table == hilbert, 'graded character table')
    require(dimension(kernel) + dimension(image) == dimension(source),
            'no collisions among surviving monomials')

    # Varying the monic polynomial P contributes G * S_r, where G is
    # proportional to x0^(d-r) or, in the non-Fermat model, x0^(d-3) x1.
    natural = set()
    for a in range(1, r):
        for b in range(r - a + 1):
            t = r - a - b
            y = normal(d - r - int(loop) + a, b + int(loop), d, loop)
            if y is not None:
                natural.add((*y, t))
    require(natural == kernel, 'kernel equals the substitution directions')
    if r > 2:
        require((d - r + 1, r - 1, 0) in kernel, 'non-invariant tangent')

    # The residue numerator acquires an extra character +1 from the
    # ambient volume form. An ambient middle class is always invariant.
    hodge = [hilbert[(q + 1) * d - n - 2] for q in range(n + 1)]
    require(hodge[0][-1] == 1, 'one invariant top form')
    b_ring = sum(sum(level[:-1]) for level in hodge)

    N = sum(comb(n + d - a, n) for a in range(1, d + 1) if a % r)
    excess = sum(comb(n + r - a, n) for a in range(1, r - 1))
    p = comb(n + r, n + 1)
    c = N - 2 * (n + 1) - excess
    m = N - (n + 1)
    numerator = (r - 1) * ((d - 1)**(n + 1) + (-1)**n * (1 - int(loop)))
    b, rem = divmod(numerator, r)
    require(not rem and b == b_ring, 'fixed-point count versus residues')
    require(N == dimension(source) + 2 * (n + 1), 'Jacobian corrections')
    require(p == sum(hodge[0]), 'top degree count')
    require(excess == dimension(kernel) and c == dimension(image), 'normal rank')
    require(0 < c and c + p - 1 == m < b, 'threshold and redundancy')
    return N, excess, p, c, b, m


def report():
    print('n r | N excess top codimension cycles threshold')
    cases = 0
    for n in range(2, 13):
        for r in range(2, n + 2):
            if r == 2 or (n + 1) % r == 0:
                row = check(n, r)
                cases += 1
                if n <= 4:
                    print(n, r, '|', *row)
    print('Graded character, multiplication and fixed-point checks', cases)


if __name__ == '__main__':
    report()
