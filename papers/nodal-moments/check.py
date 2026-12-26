#!/usr/bin/env python3
"""Finite checks for When does the last moment raise the rank? Python 3.10+.

Run python3 check.py to reproduce checks.txt. moment_ranks takes homogeneous
point representatives and gradient ratios in the same frames, over F_p.
It does not verify nodality, good reduction or an upper bound over C.
The paper justifies the two uses of finite enumeration in the proofs.
"""

from collections import Counter
from itertools import permutations, product
from math import isqrt


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def is_prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def extend(basis, vectors, p):
    """Extend an echelon basis in insertion order, normalising each pivot."""
    for col in vectors:
        v = [a % p for a in col]
        for j, u in basis.items():
            a = v[j]
            if a:
                v = [(x - a*y) % p for x, y in zip(v, u, strict=True)]
        j = next((i for i, x in enumerate(v) if x), None)
        if j is not None:
            inv = pow(v[j], -1, p)
            basis[j] = [inv*x % p for x in v]
    return len(basis)


def evaluations(points, degree, p):
    """Use S_k = sum X_i S_(k-1), keeping only a basis at each step."""
    if degree < 0 or not points:
        return {}, []
    coordinates = list(zip(*points, strict=True))
    basis = {0: [1]*len(points)}
    ranks = [1]
    for _ in range(degree):
        previous, basis = list(basis.values()), {}
        for x in coordinates:
            extend(basis, ([a*b for a, b in zip(x, u, strict=True)]
                           for u in previous), p)
            if len(basis) == len(points):
                break
        ranks.append(len(basis))
    return basis, ranks


def moment_ranks(points, ratios, n, e, d, p):
    """Return all n+1 cumulative ranks in (1), computed over F_p.

    Supply the ratios t in grad G = t grad F. The routine accepts a subset
    of the nodes. In that case the result concerns only the selected rows.
    """
    if n < 2 or e < 2 or d < 1 or not is_prime(p):
        raise ValueError("Expected n >= 2, e >= 2, d >= 1 and p prime.")
    if len(ratios) != len(points) or any(
            len(z) != 2*n+2 or not any(x % p for x in z) for z in points):
        raise ValueError("Supply one ratio per nonzero point of length 2n+2.")
    basis, ranks, cache = {}, [], {}
    for j in range(n+1):
        degree = (j+1)*e+(n-j)*d-2*n-2
        if len(basis) < len(points) and degree >= 0:
            if degree not in cache:
                cache[degree] = evaluations(points, degree, p)[0]
            weights = [pow(t, j, p) for t in ratios]
            extend(basis, ([w*x for w, x in zip(weights, u, strict=True)]
                           for u in cache[degree].values()), p)
        ranks.append(len(basis))
    return ranks


def three_blocks():
    p = 963181
    require(is_prime(p))
    mu = (1, 39293, 39294, 923887, 923888, 963180)
    require(len(set(mu)) == 6 and all(pow(x, 6, p) == 1 for x in mu))
    # One seed per orbit in the fibre db=(0,1).
    seeds = [(1, 0), (787267, 7601), (651731, 106450),
             (238678, 266732), (893463, 240158), (477885, 210257)]
    fibre = [(x*a % p, y*a % p) for x, y in seeds for a in mu]
    require(len(set(fibre)) == 36)
    slopes = {x*pow(y, -1, p) % p for x, y in fibre if y}
    require(len(slopes) == 5)
    for v in slopes:
        require((6*v**5-1) % p == 0 and (42+35*v) % p != 0, v)
    for x, y in fibre:
        require((6*x**5*y - y**6) % p == 0)
        require((x**6 - 6*x*y**5 - 7*y**6) % p == 1)
        a, b, c = 30*x**4*y, 6*x**5 - 6*y**5, -30*x*y**4 - 42*y**5
        require((a*c - b*b) % p, x, y)
    # Fix the first block up to simultaneous rotation.
    points = [u+v+w for u, v, w in product(seeds, fibre, fibre)
              if (u[1]+v[1]+w[1]) % p == 0]
    types = Counter(tuple(i for i in range(3) if v[2*i+1] == 0)
                    for v in points)
    require(types == {(0, 1, 2): 36, (0,): 30, (1,): 30, (2,): 30, (): 10})
    require(len(points) == len(set(points)) == 136)
    basis, ranks = evaluations(points, 9, p)
    require(len(basis) == 132)
    gains = [len(basis)]
    for i in range(3):
        j = (i+1) % 3
        gains.append(extend(basis, [[v[2*i]**5*v[2*j+1]**10 for v in points]], p))
    gains.append(extend(basis, [[(v[0]*v[2]*v[4])**5 for v in points]], p))
    require(gains == [132, 133, 134, 135, 136])
    require(moment_ranks(points, [1]*136, 2, 7, 1, p) == [31, 132, 136])
    print("Three blocks | p =", p, "| 36 + 3 x 30 + 10 =", len(points), "nodes")
    print("  Degrees 0 to 9", ranks, "| adding P1, P2, P3, P0", gains)


def phases():
    p, zeta = 82307, 13115
    require(is_prime(p) and zeta != 1 and pow(zeta, 7, p) == 1)
    roots = [a for a in range(p) if (pow(a, 6, p)-a-1) % p == 0]
    require(len(roots) == 6)
    require(extend({}, ([pow(r, h, p) for h in range(6)] for r in roots), p) == 6)
    degrees = [0, 1, 2, 3, 4, 6]
    require(all((5+b) % 6 != 4 and (15-b) % 6 != 4 for b in degrees))
    ranks = []
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        exponents = [5*i+b*j+(10-b)*k for b in degrees]
        require(len({q % 7 for q in exponents}) == 6)
        # Rows on page 10, divided by rho_r^5.
        rows = [[pow(r, h, p)*(-1)**(10-b)*pow(zeta, -a*q, p)
                 for h in range(6) for b, q in zip(degrees, exponents, strict=True)]
                for r, a in product(roots, range(6))]
        ranks.append(extend({}, rows, p))
    require(ranks == [36]*3)
    print("Phases | p =", p, "| blocks", ranks, "| root tensor rank", len(roots)**3)


def fermat():
    p, w = 1009, 375
    require(is_prime(p) and (w*w-w+1) % p == 0)
    # Select tuples by exact addition in Z[w] before reducing.
    units = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    points = [tuple((a+w*b) % p for a, b in v)+(1,)
              for v in product(units, repeat=5)
              if sum(a for a, b in v) == 1 and sum(b for a, b in v) == 1]
    require(len(points) == len(set(points)) == 220)
    B = 1+w
    for v in points:
        require((sum(v[:5])-B*v[5]) % p == 0)
        require((sum(pow(x, 7, p) for x in v[:5])-B*pow(v[5], 7, p)) % p == 0)
        require(all(pow(x, 6, p) == 1 for x in v))
    basis, ranks = evaluations(points, 7, p)
    require(len(basis) == 220)
    print("Fermat | p =", p, "| nodes", len(points), "| degrees 0 to 7", ranks)


def cubic():
    # Characters of mu_2 x mu_26 in (x0,x1,x2) = (1,u,sigma*u^(-3)).
    def labels(k):
        return {(b % 2, (i-3*b) % 26) for b in range(k+1)
                for i in range(k-b+1)}

    def shift(c, j):
        return {(b, (i+j) % 26) for b, i in c}

    all_labels = set(product(range(2), range(26)))
    earlier = labels(11) | shift(labels(7), 6)
    require(all_labels - earlier == {(1, 10)} and earlier == labels(11))
    require(earlier | shift(labels(3), 12) == all_labels)
    require((1, (12+1-3) % 26) == (1, 10))
    require([len(labels(k)) for k in (3, 5, 6, 7)] == [10, 21, 28, 36])
    # Possible ratios t' must have t', u^2 t', u^(-6) t' in H_6.
    ratios = labels(6) & shift(labels(6), -2) & shift(labels(6), 6)
    require(ratios == labels(4) | {(0, 6)})
    require(len(ratios) == 16 and len(labels(4)) == 15)

    def space(j):
        fixed = labels(4+j) | shift(labels(j), 6)
        mixed = labels(4+j) | {((b+h) % 2, (i+k) % 26)
                               for b, i in labels(j) for h, k in ratios}
        require(fixed == mixed)
        return fixed

    v1, v2 = space(1), space(2)
    require((len(v1), len(v2)) == (24, 31))
    pairs = [((b, i), (1-b, (10-i) % 26)) for b, i in sorted(v1)
             if (1-b, (10-i) % 26) in v2]
    require(len(pairs) == 3)
    print("Cubic | 52 nodes | ranks 51, 52 | ratio space 16, quotient 1")
    print("  24 + 31 > 52 | paired labels", pairs)

    # Independent evaluation on the actual points and the mixed Hessian block.
    p = 53
    points, t = [], []
    for u in range(1, p):
        if pow(u, 26, p) != 1:
            continue
        for sign in (-1, 1):
            v = sign*pow(u, -3, p) % p
            r = pow(u, 6, p)
            require((v**6-r*u**2) % p == 0 and (1-r*v**2) % p == 0)
            det = (-8*u**7)*(-2*u**6*v) - (-6*u**5*v**2)*(6*v**5)
            require(det % p == 52*sign*pow(u, 10, p) % p)
            require(det*pow(52*sign*u**10, -1, p) % p == 1)
            points.append((1, u, v, 0, 0, 0))
            t.append(r)
    require(len(set(points)) == 52)
    require(moment_ranks(points, t, 2, 3, 7, p) == [51, 51, 52])
    # Changing homogeneous representatives also changes the gradient ratios.
    scaled = [tuple(a*x % p for x in z) for a, z in enumerate(points, 1)]
    scaled_t = [pow(a, 4, p)*r % p for a, r in enumerate(t, 1)]
    require(moment_ranks(scaled, scaled_t, 2, 3, 7, p) == [51, 51, 52])
    print("  p = 53 | direct ranks 51, 51, 52 | 52 weighted Hessian squares equal 1")

    # Hilbert function via first differences for the second section.
    h = [1]
    for degree in (3, 1, 1, 6, 6):
        result = [0]*(len(h)+degree-1)
        for i, value in enumerate(h):
            for j in range(degree):
                result[i+j] += value
        h = result
    require(sum(h[:12]) == 107 and sum(h) == 108 and h[-1] == 1)
    require((sum(h[:6]), sum(h[:7])) == (46, 62))
    print("Cubic | 108 nodes | degree 11 rank 107 | 46 + 62 = 108")


def determinant(matrix):
    indices = range(len(matrix))
    total = 0
    for perm in permutations(indices):
        v = (-1)**sum(perm[i] > perm[j] for i in indices for j in range(i))
        for i in indices:
            v *= matrix[i][perm[i]]
        total += v
    return total


def quadrics():
    values = [1, 4, 6]
    weights = [values[1]-values[2], values[2]-values[0], values[0]-values[1]]
    moments = [sum(w*t**k for w, t in zip(weights, values, strict=True))
               for k in range(3)]
    require(moments == [0, 0, -30])
    for i, t in enumerate(values):
        b, c = [u-t for u in values if u != t]
        h = [[b, 0, 0, 0], [0, b, 0, 0], [0, 0, c, 0], [0, 0, 0, c]]
        require(weights[i]**2*determinant(h) == moments[-1]**2)
    # The two isotropic points in each binary block over F_13.
    points = [(0,)*(2*i)+(1, y)+(0,)*(4-2*i) for i in range(3) for y in (5, 8)]
    ratios = [a for a in values for _ in (0, 1)]
    require(moment_ranks(points, ratios, 2, 2, 2, 13) == [1, 2, 3])
    require(moment_ranks([points[0]], [1], 2, 2, 1, 13) == [0, 0, 1])
    print("Quadrics | moments", moments, "| weighted Hessian squares", moments[-1]**2)


if __name__ == "__main__":
    cubic()
    three_blocks()
    phases()
    fermat()
    quadrics()
    print("All finite checks passed.")
