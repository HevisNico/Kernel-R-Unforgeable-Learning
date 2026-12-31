"""Finite checks for Can seven sheets carry the class?

>>> partitions(7)
((3, 4), (7,))
>>> slice_gaps()
(54, 108, 216)
>>> pairing()
(39, 24)
>>> line_counts()
(27, 45, 10, 16, 5)
>>> join_table()
((0, 1, -1), (1, -1, 3), (-1, 3, -5))
>>> ramification()
(27,)
"""

from itertools import combinations, product


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def partitions(n, start=3):
    if not n:
        return ((),)
    return tuple((a,)+b for a in range(start, n+1)
                 for b in partitions(n-a, a))


def slice_gaps():
    """Lower bound times H^2 minus the square of the H-degree."""
    def residual(i, j, shared):
        return 21-3*i-3*j+3*shared

    require(residual(4, 3, 0) == 0)
    a = residual(4, 4, 4)
    b = residual(3, 3, 3)
    c = residual(3, 3, 0)
    gaps = 21*2*a-18**2, 21*2*(b-2*c)-12**2, 21*6*b-36**2
    require(all(g > 0 for g in gaps))
    return gaps


def linear(k):
    """Intersection of linear spaces with k common vector dimensions."""
    return (1-(-2)**k)//3


def join_table():
    table = []
    for i in range(3):
        a = linear(i)
        row = []
        for j in range(3):
            b = linear(j)
            require(linear(i+j) == a+b-3*a*b)
            row.append(linear(i+j))
        table.append(tuple(row))
    return tuple(table)


def recovery():
    """Check recovery on the primitive tensor part and its complement."""
    # Use d(D) as the independent scalar, with R in the kernel of d.
    for d, r in product(range(-3, 4), repeat=2):
        # Work with the integral vector 3D = -Jd + 3R.
        three_D = (-d, 3*r)
        three_phi = (3*d-3*three_D[0], -3*three_D[1])
        require(-3*three_phi[0] == -18*d)
        require((3*d-three_phi[0], -three_phi[1]) ==
                tuple(3*x for x in three_D))
    # After applying d to each equation the matrix is 6I - 11^t.
    return 3*6**2


def pairing():
    weights = (4, 2, 1)
    first = (linear(4), linear(3), linear(3))
    rotated = (linear(0), linear(1), linear(0))
    value = -3*sum(n*(a-b) for n, a, b in zip(weights, first, rotated))
    residual = 3*sum(weights)-2*3*min(partitions(7)[0])
    bound = (linear(3)-linear(4))*residual
    require(value > bound)
    return value, bound


def line_counts():
    """Compute intersections in the marked plane blow-up basis."""
    indices = range(6)
    lines = []
    for i in indices:
        lines.append((0,)+tuple(int(j == i) for j in indices))
        lines.append((2,)+tuple(-int(j != i) for j in indices))
    for pair in combinations(indices, 2):
        lines.append((1,)+tuple(-int(j in pair) for j in indices))

    def dot(u, v):
        return u[0]*v[0]-sum(x*y for x, y in zip(u[1:], v[1:]))

    h = (3,)+(-1,)*6
    triples = [t for t in combinations(lines, 3)
               if tuple(map(sum, zip(*t))) == h]
    require(tuple(map(sum, zip(*lines))) == tuple(9*x for x in h))
    for line in lines:
        require(dot(line, h) == 1 and dot(line, line) == -1)
        near = sum(dot(line, j) == 1 for j in lines)
        far = sum(dot(line, j) == 0 for j in lines)
        count = sum(line in t for t in triples)
        require((near, far, count) == (10, 16, 5))
    return len(lines), len(triples), near, far, count


def ramification():
    return tuple(a for a in range(9, 28) if 6*(27-a) >= a*(27-a))


if __name__ == "__main__":
    for weights in ((3, 1, 0), (4, 2, 1)):
        degree = sum(weights)
        require(4*weights[0]-degree > degree and 27 > 3*degree)
        print("Cone partitions in degree", degree, partitions(degree))
    print("Gaps in the surface index inequalities", slice_gaps())
    print("Join intersection table", join_table())
    print("Determinant for the three primitive transfers", recovery())
    print("Required pairing and degree bound", pairing())
    print("Lines, triples, neighbours, skew lines, triples per line", line_counts())
    print("Possible ramified counts with no large unramified line", ramification())
