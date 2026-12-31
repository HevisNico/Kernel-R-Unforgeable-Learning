"""Exact checks for How long do the periods agree?

>>> rotation(3, 1)
(Fraction(11, 7), [1, 4, 7, 10])
>>> dimensions()
(22, 23, 231, 10)
"""

from fractions import Fraction
from itertools import permutations

P = 67


def require(condition):
    if not condition:
        raise ArithmeticError("check failed")


def rotation(a, b):
    """Trace of conjugate(alpha)/alpha and admissible degrees through ten."""
    n = a*a - a*b + b*b
    return Fraction((2*a-b)**2 - 2*n, n), [j for j in range(11) if j % 3 == 1]


def dimensions():
    return 20 + 5 - 3, 20 + 3, 22 * 21 // 2, 2 * (2 * 2 + 1)


def triangle_data(delta, root, perturb):
    """Evaluate the tangent equations on two interpolation grids.

    Unknowns are xi, eta, lambda (three coefficients each), changes in
    the w and u coefficients of the three factors, the overall scale,
    then two sets of three coefficients for the pair products.
    Each factor has z coefficient one. We evaluate at w = 1.
    """
    rows = []
    for z in range(4):
        for u in range(4-z):
            def form(i):
                return delta[i] + z*delta[i+1] + u*delta[i+2]

            xi, eta, lam = form(0), form(3), form(6)
            lines = [z-pow(root, i, P)*u for i in range(3)]
            moves = [delta[9+2*i]+delta[10+2*i]*u for i in range(3)]
            pairs, changes = [], []
            for i in range(3):
                j, k = (i+1) % 3, (i+2) % 3
                pairs.append(lines[j]*lines[k])
                changes.append(moves[j]*lines[k] + moves[k]*lines[j])
            product_change = (delta[15]*(z**3-u**3)
                              + sum(t*r for t, r in zip(moves, pairs)))
            restriction = ((1+17*z+13*z*z)*lam + z*z*(2*xi+3*eta)
                           + perturb*z*u)
            rows.append((restriction-product_change) % P)
            if z+u > 2:
                continue
            # At the origin, the two quadrics are 2*z^2 and 3*z^2.
            # z^2 is the average of the three pair products.
            dx = (1+7*z)*eta + 10*z*xi + 19*lam
            dy = (1+7*z)*xi + 22*z*eta + 23*lam
            for value, scale, start in ((dx, 2, 16), (dy, 3, 19)):
                span = scale*sum(changes)*pow(3, -1, P)
                span += sum(delta[start+i]*pairs[i] for i in range(3))
                rows.append((value-span) % P)
    return rows


def solve(matrix, rhs):
    n = len(matrix)
    aug = [list(row) + [entry] for row, entry in zip(matrix, rhs)]
    det = 1
    for i in range(n):
        pos = next(j for j in range(i, n) if aug[j][i] % P)
        if pos != i:
            aug[pos], aug[i] = aug[i], aug[pos]
            det = -det
        det = det * aug[i][i] % P
        unit = pow(aug[i][i], -1, P)
        aug[i] = [x*unit % P for x in aug[i]]
        for k in range(n):
            if k != i:
                aug[k] = [(x-aug[k][i]*y) % P for x, y in zip(aug[k], aug[i])]
    return det, [r[-1] for r in aug]


def flag(root):
    require((1+root+root**2) % P == 0)
    cols = [triangle_data([int(j == k) for j in range(22)], root, 0)
            for k in range(22)]
    vector = triangle_data([0]*22, root, -1)
    require(len(vector) == 22)
    det, answer = solve(list(zip(*cols)), vector)
    require(triangle_data(answer, root, 1) == [0]*22)
    # First variation of det of the three line equations in w,z,u.
    mat = [[answer[9+2*i], 1, -pow(root, i, P)] for i in range(3)]
    sep = 0
    for perm in permutations(range(3)):
        inv = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        sep += (-1)**inv * mat[0][perm[0]]*mat[1][perm[1]]*mat[2][perm[2]]
    require(det % P and sep % P)
    return det % P, sep % P


if __name__ == "__main__":
    for r in (37, 29):
        print(f"Root {r}, flag determinant and separation derivative:", flag(r))
    trace, degrees = rotation(3, 1)
    require(trace == Fraction(11, 7) and trace.denominator > 1)
    print("Rotation trace and allowed degrees through ten:", trace, degrees)
    print("Incidence bound, product dimension, Lie dimensions:", dimensions())
