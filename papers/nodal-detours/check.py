#!/usr/bin/env python3
"""What can the nodes reconstruct? Python 3.10+, standard library.

Compare directed distances with the graded resolution of the minors.
The geometric arguments and smoothness assumptions are in the paper.
"""
from collections import Counter, deque
from itertools import product
from math import comb, prod


def require(test):
    if not test:
        raise ArithmeticError("Finite check failed")


def convolution(degrees):
    """Coefficients of the product of (1 + ... + z^(k-1))."""
    result = [1]
    for k in degrees:
        require(k > 0)
        row = [0] * (len(result) + k - 1)
        for i, x in enumerate(result):
            for j in range(k):
                row[i+j] += x
        result = row
    return result


def profiles(histogram, s):
    """Hilbert function and gaps when the maximum distance is s+1."""
    require(max(histogram) == s+1)
    total, h = 0, {}
    for j in range(s+2):
        total += histogram[j]
        h[j] = total
    values = {j: total - h[j] - h[s-j] for j in range(s+1)}
    require(min(values.values()) >= 0)
    return h, Counter({j: v for j, v in values.items() if v})


def distances(steps, moduli, target):
    """Directed distances in the generated subgroup with a unique farthest target."""
    origin = (0,) * len(moduli)

    def add(u, v, sign=1):
        return tuple((x+sign*y) % m for x, y, m in zip(u, v, moduli, strict=True))

    lengths = {origin: 0}
    queue = deque([origin])
    while queue:
        x = queue.popleft()
        for g in steps:
            y = add(x, g)
            if y not in lengths:
                lengths[y] = lengths[x] + 1
                queue.append(y)
    maximum = lengths[target]
    require([v for v in lengths if lengths[v] >= maximum] == [target])
    detours = {}
    for x, dx in lengths.items():
        detour = dx + lengths[add(target, x, -1)] - maximum
        require(detour >= 0)
        if detour:
            detours[x] = detour
    h, profile = profiles(Counter(lengths.values()), maximum-1)
    require(sum(detours.values()) == sum(profile.values()))
    return lengths, detours, h, profile


def terminal_vertices(lengths, steps, moduli):
    """Socle after reduction by the constant coordinate."""
    return {x for x, h in lengths.items()
            if all(lengths[tuple((v+w) % k for v, w, k in
                                   zip(x, g, moduli, strict=True))] <= h for g in steps)}


def hilbert_minors(n, delta, m, j):
    """Degree j of the quotient by the minors from the graded resolution."""
    def free_dimension(k):
        return comb(n+k, n) if k >= 0 else 0
    h = free_dimension(j)
    for p in range(1, n+1):
        h += (-1)**p * comb(n+1, p+1) * sum(
            free_dimension(j - q*m - (p+1-q)*delta) for q in range(1, p+1))
    return h


def family(n, delta, m):
    """Character distances and detours for the family on page 8."""
    require(n >= 2 and m > delta >= 1)
    a = m-delta
    N = sum(m**(n-i) * delta**i for i in range(n+1))
    s = (n+1)*(delta-1) + n*a

    def character(v):
        # Relation matrix M in columns with indices from 1 through n.
        # M_ij = m*[i=1] + delta*[i=j] - m*[i=j+1].
        # Compute w = N M^{-1} v by the row recurrence.
        total = sum(vi * sum(m**k * delta**(n-1-k) for k in range(n-i))
                    for i, vi in enumerate(v))
        w, previous = [], -total
        for vi in v:
            quotient, remainder = divmod(N*vi + m*previous, delta)
            require(remainder == 0)
            w.append(quotient)
            previous = quotient
        require(sum(w) == total)
        return tuple(x % N for x in w)

    steps = [character([int(i == j) for i in range(n)]) for j in range(n)]
    for j in range(n):
        relation = [m*int(i == 0)+delta*int(i == j)-m*int(i == j+1)
                    for i in range(n)]
        require(character(relation) == (0,)*n)

    def chi(q, b):
        return character([v + q*m*int(i == 0) for i, v in enumerate(b)])

    target = chi(n, (delta-1,)*n)
    lengths, detours, h, profile = distances(steps, (N,)*n, target)
    require(len(lengths) == N and lengths[target] == s+1)
    require(all(v == hilbert_minors(n, delta, m, j) for j, v in h.items()))
    expected_detours = {}
    for q in range(1, n):
        for b in product(range(delta), repeat=n):
            x = chi(q, b)
            require(x not in expected_detours)
            require(lengths[x] == q*a + sum(b) + delta)
            expected_detours[x] = delta
    terminal = terminal_vertices(lengths, steps, (N,)*n)
    require(terminal == {chi(q, (delta-1,)*n) for q in range(1, n+1)})
    require(detours == expected_detours)
    series = convolution([delta]*(n+1))
    expected = Counter()
    for q in range(1, n):
        for i, v in enumerate(series):
            expected[i+q*a] += v
    require(profile == expected)
    require(sum(profile.values()) == (n-1)*delta**(n+1))
    return N, len(detours), sum(profile.values())


def cubic():
    lengths, detours, h, profile = distances([(0, 1), (1, -3)], (2, 26), (1, 10))
    peaks = terminal_vertices(lengths, [(0, 1), (1, -3)], (2, 26))
    require(peaks == {(1, 4), (1, 10)})
    other = [x for x in lengths if lengths[x] > 4
              and lengths[((1-x[0]) % 2, (10-x[1]) % 26)] > 7]
    require(other == [(0, 6)])
    print("Terminal vertices", sorted(peaks), "| recovered ratio", other[0])
    require(detours == {(0, 6): 2, (0, 7): 2, (1, 3): 2, (1, 4): 2})
    require(profile == {4: 1, 5: 3, 6: 3, 7: 1})
    require(h[11] == 51 and h[12] == 52)
    # T_j is the image of the first weight in D_j. The label of t is (0,6).
    for j in range(12):
        initial = {x for x, v in lengths.items() if v <= j}
        shifted = {(b, (k+6) % 26) for (b, k), v in lengths.items() if v <= j-4}
        require(len(shifted-initial) == profile[j])
    # The target is the character of t^2 x_0 x_1 x_2.
    require((1, (12+1-3) % 26) == (1, 10))
    print("52 points | vertices and detours", dict(sorted(detours.items())))
    print("  profile", dict(profile), "| total", sum(profile.values()))
    coeff = convolution([3, 1, 1, 6, 6])
    h, profile = profiles(dict(enumerate(coeff)), 11)
    require((h[5], h[6], h[11], h[12]) == (46, 62, 107, 108))
    require(not profile)
    print("108 points | h_5 + h_6 = 46 + 62 | total 0")


def box(m):
    steps = [tuple(int(i == j) for i in range(3)) for j in range(3)]
    dist, detours, h, profile = distances(steps, (m,)*3, (m-1,)*3)
    require(terminal_vertices(dist, steps, (m,)*3) == {(m-1,)*3})
    require(len(dist) == m**3 and not detours and not profile)
    require(all(k == sum(v) for v, k in dist.items()))
    require(h[3*m-4] == m**3-1)


def surfaces():
    # Kuenneth formula for O(a,b) on P^1 x P^1.
    def h1(a, b):
        return max(0, -1-a)*max(0, b+1) + max(0, -1-b)*max(0, a+1)

    for t in range(-20, 21):
        require(h1(t, 2*t) == 0)
        require(h1(t, 4+2*t) == int(t == -2))
        require(h1(2+t, 3+2*t) == 0)
    for e in range(2, 10):
        sigma = 4*(15-6*e+e**2)-4-2*((4-e)+(10-2*e))
        require(sigma == 4*e**2-18*e+28)
        if e < 4:
            print("Surface (1,2) | e =", e, "| square =", sigma,
                  "| discriminant =", e*sigma-16, "| predicted total =", e*sigma-14)
        # Self-intersection of complete intersection surfaces.
        for deg in product(range(1, e), repeat=3):
            b = prod(deg)
            sigma = b*(e*e - e*sum(deg) +
                       sum(deg[i]*deg[j] for i in range(3) for j in range(i)))
            require(e*sigma - b*b == b*prod(e-i for i in deg))


def reconstruction():
    # Arithmetic in Z[zeta], zeta^2 + zeta + 1 = 0.
    def multiply(x, y):
        a, b = x
        c, d = y
        return (a*c-b*d, a*d+b*c-b*d)

    def difference(x, y):
        return (x[0]-y[0], x[1]-y[1])

    one, zeta = (1, 0), (0, 1)
    slope = multiply(zeta, zeta)
    require(multiply(slope, zeta) == one)
    require(multiply(multiply(slope, slope), slope) == one)  # F|L = 2 y_0^3.
    a = difference(one, zeta)
    b = difference((-1, 0), multiply(zeta, (0, -1)))
    require(a != (0, 0) and multiply(a, slope) == b)
    # Allowed normal quadrics for the 52 points.
    lengths = distances([(0, 1), (1, -3)], (2, 26), (1, 10))[0]
    allowed = []
    for p in range(3):
        for q in range(3-p):
            if lengths[(q % 2, (6+p-3*q) % 26)] <= 6:
                allowed.append((2-p-q, p, q))
    require(set(allowed) == {(2, 0, 0), (0, 2, 0), (0, 0, 2)})
    require(3*len(allowed) + 3*comb(4, 2) + comb(5, 3) == 37)
    print("Cubics | 37 coefficients | recovered slope zeta^2 =", slope)


def monomials(n, d):
    if n == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for tail in monomials(n-1, d-i):
                yield (i,) + tail


def binary_quotient(n, e, r):
    # Dimension of the quotient on page 23 by elimination over Q.
    # The g_j have terms mixing the binary variables with z.
    from fractions import Fraction
    b = n + 1 - r
    size, k = 2*r+b, (n+1)*(e-2)
    require(1 <= r <= n+1 and e >= 3)

    def survives(v):
        return all(v[2*i]+v[2*i+1] < e-1 for i in range(r))

    columns = {v: j for j, v in enumerate(v for v in monomials(size, k)
                                           if survives(v))}
    pivots = {}
    for j in range(b):
        for mu in monomials(size, k-e+1):
            if not survives(mu):
                continue
            # g_j = z_j^(e-1) + u_1 z_(j+1)^(e-2) + v_r^(e-1).
            # The last term vanishes modulo the binary powers.
            v, w = list(mu), list(mu)
            v[2*r+j] += e-1
            w[0] += 1
            w[2*r+(j+1) % b] += e-2
            row = {columns[tuple(v)]: Fraction(1)}
            if survives(w):
                row[columns[tuple(w)]] = Fraction(1)
            while row:
                i = min(row)
                c = row[i]
                if i not in pivots:
                    pivots[i] = {h: x/c for h, x in row.items()}
                    break
                for h, x in pivots[i].items():
                    val = row.get(h, 0) - c*x
                    if val:
                        row[h] = val
                    else:
                        row.pop(h, None)
    dimension = len(columns) - len(pivots)
    require(dimension == (e-1)**r)
    return dimension


def six_planes():
    # Excess intersection coefficients and the inverse Gram matrix.
    from fractions import Fraction
    for n in range(2, 13):

        def intersection(q):
            return sum(comb(q+1, k) * (-3)**(q-k) for k in range(q+1))

        def gram(i, j):
            q = n if i == j else n-2
            return intersection(q) - Fraction(1, 3)

        def inverse(i, j):
            return Fraction(-1, (-2)**(n-1))*(int(i == j)-Fraction(1, 9))

        for i in range(6):
            for j in range(6):
                require(sum(gram(i, k)*inverse(k, j) for k in range(6)) == int(i == j))
    print("Six planes | excess formula and inverse Gram matrix for n = 2 through 12")


if __name__ == "__main__":
    cubic()
    reconstruction()
    six_planes()
    blocks = [(2, 3, 1), (2, 4, 2), (2, 4, 3), (3, 4, 2), (3, 5, 1)]
    print("Binary quotients | dimensions", [binary_quotient(*v) for v in blocks])
    for m in range(2, 11):
        box(m)
    surfaces()
    cases = [(n, delta, m) for n in range(2, 6) for delta in range(1, 4)
           for m in (delta+1, 2*delta+1, 3*delta+1)]
    cases += [(2, 2, 6), (2, 4, 8), (3, 4, 8), (4, 2, 4), (6, 2, 3)]
    results = [family(*case) for case in cases]
    print(len(cases), "cyclic cases | largest order",
          max(N for N, _, _ in results))
    print("9 boxes | all finite checks passed.")
