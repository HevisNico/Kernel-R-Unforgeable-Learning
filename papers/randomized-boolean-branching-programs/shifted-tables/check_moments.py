"""Exact finite checks for Sampling sparse polynomial supports over finite fields.

Use Python 3.10+ without -O. These are small tests of individual statements.
The sampler checks use small degrees and field sizes, not the asymptotic
constants in the existence proof.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod


def vectors(q, n):
    return product(range(q), repeat=n)


def field_tables(q):
    """Table arithmetic for the primes below and GF(4) with t^2=t+1."""
    if q == 4:
        add = [[i ^ j for j in range(q)] for i in range(q)]
        mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    else:
        add = [[(i+j) % q for j in range(q)] for i in range(q)]
        mul = [[(i*j) % q for j in range(q)] for i in range(q)]
    return add, mul


def rank(rows, add, mul):
    pivots = {}
    for row in rows:
        for i, a in enumerate(row):
            if a == 0:
                continue
            if i not in pivots:
                inv = mul[a].index(1)
                pivots[i] = [mul[inv][x] for x in row]
                break
            neg = add[a].index(0)
            for j, b in enumerate(pivots[i]):
                row[j] = add[row[j]][mul[neg][b]]
    return len(pivots)


def check_moment_ranks():
    # Exhaust every assignment of weights (including zero) to the nodes.
    # A nonzero field weight need not have value one.
    total = cancellation = 0
    for q in (2, 3, 4, 5):
        add, mul = field_tables(q)
        for weights in vectors(q, q):
            count = sum(w != 0 for w in weights)
            powers = list(weights)
            moments = []
            for _ in range(2*q):
                s = 0
                for w in powers:
                    s = add[s][w]
                moments.append(s)
                powers = [mul[z][v] for z, v in enumerate(powers)]
            for size in range(max(1, count), q+1):
                ranks = [rank([moments[j+e:j+e+size] for j in range(size)], add, mul)
                         for e in range(2)]
                assert ranks == [count, count - (weights[0] != 0)]
                total += 1
                cancellation += bool(weights[0] and not moments[0])
    assert cancellation > 0
    print(f"Hankel ranks over GF(2), GF(3), GF(4), GF(5): {total} cases, "
          f"{cancellation} with nonzero origin and zero total")


def check_degree():
    # For q=3, three variables and two parameters, compute each x-polynomial
    # as a truth table and recover its degree by tensor Lagrange interpolation.
    q = 3
    points = list(vectors(q, 3))
    params = list(vectors(q, 2))
    basis = [((1-i*i) % q, (2*i) % q, (-1) % q) for i in range(q)]
    transform = [[prod(basis[x[i]][e[i]] for i in range(3)) % q
                  for x in points] for e in points]
    def degree(values):
        return max((sum(e) for e, row in zip(points, transform)
                    if sum(r*v for r, v in zip(row, values)) % q), default=-1)

    # Degree 4 = (q-1)d, with d=2. The second table has one extra degree.
    g = {(x, y, z): (1-(x-y*y)**2 + (x*y)**2) % q for x, y, z in points}
    functions = [g, {x: (v*x[2]) % q for x, v in g.items()}]
    for a, tab in enumerate(functions):
        assert degree([tab[x] for x in points]) == 4+a
    count = 0
    for u in points:
        for v in points:
            shifts = [tuple((a*i+b*j) % q for i, j in zip(u, v)) for a, b in params]
            planes = [[tuple((i+j) % q for i, j in zip(x, y)) for y in shifts]
                      for x in points]
            for a, tab in enumerate(functions):
                values = [[tab[x] for x in line] for line in planes]
                for i, j in params:
                    w = [(s**i * t**j) % q for s, t in params]
                    m = [sum(k*l for k, l in zip(w, row)) % q for row in values]
                    assert degree(m) <= i+j+a
                    count += 1
    print(f"Degree drop over GF(3): {count} weighted sums, including singular matrices")


def multiply_pair(a, b, p):
    # GF(p^2), represented by pairs with t^2=-1 for p=3 or 7.
    x, y = a
    z, w = b
    return ((x*z-y*w) % p, (x*w+y*z) % p)


def check_curve():
    for n, d in ((3, 4), (5, 3), (10, 2)):
        base = 1+d*n**d
        exps = [sum(i**j * base**j for j in range(d+1)) for i in range(1, n+1)]
        sums = [sum(s) for l in range(d+1) for s in combinations_with_replacement(exps, l)]
        assert len(set(sums)) == len(sums)

    # For two variables of degree two, (1,3) also separates the six monomials.
    # With eta=1/2, M=24 exceeds 7. Descend from GF(49) as on page 3.
    p = 7
    samples = Counter()
    for z in vectors(p, 2):
        z3 = multiply_pair(multiply_pair(z, z, p), z, p)
        for a, b in vectors(p, 2):
            samples[((a*z[0]+b*z[1]) % p, (a*z3[0]+b*z3[1]) % p)] += 1
    assert samples.total() == p**4
    worst = 0
    # Scale the first nonzero coefficient to one. This preserves all zeros.
    classes = 0
    for i in range(6):
        for suffix in vectors(p, 5-i):
            a, b, c, d, e, f = (0,)*i + (1,) + suffix
            zeros = sum(w for (x, y), w in samples.items()
                        if (a+b*x+c*y+d*x*x+e*x*y+f*y*y) % p == 0)
            worst = max(worst, zeros)
            classes += 1
    assert classes*(p-1) == p**6-1 and 2*worst <= samples.total()
    print(f"Extension projection GF(49) to GF(7): {classes} classes of quadratics, "
          f"worst zero fraction {worst}/{samples.total()}")

def check_small_bias():
    p = 3
    xlaw = Counter()
    for u in vectors(p, 2):
        for v in vectors(p, 2):
            w = multiply_pair(v, u, p)
            xlaw[(v[0], w[0], multiply_pair(w, u, p)[0])] += 1
    slaw = Counter()
    for x, wx in xlaw.items():
        for y, wy in xlaw.items():
            slaw[tuple((a+b) % p for a, b in zip(x, y))] += wx*wy
    points = list(vectors(p, 3))
    assert slaw.total() == 81**2
    # Compute squared norms exactly using the third roots of unity.
    def norm(a, b, c):
        return a*a+b*b+c*c-a*b-b*c-a*c
    bias2 = 0
    for v in points[1:]:
        counts = [0]*p
        for x, w in xlaw.items():
            counts[sum(a*b for a, b in zip(v, x)) % p] += w
        bias2 = max(bias2, norm(*counts))
    delta = Fraction(2, 9)
    assert Fraction(bias2, 81**2) <= delta**2
    worst = 0
    uniform = slaw.total()//len(points)
    for coeff in vectors(p, 9):  # adding a constant only rotates the phase
        a, b, c, d, e, f, g, h, i = coeff
        diff = [0]*p
        for x, y, z in points:
            out = (a*x+b*y+c*z+d*x*x+e*x*y+f*x*z+g*y*y+h*y*z+i*z*z) % p
            diff[out] += slaw[x, y, z] - uniform
        worst = max(worst, norm(*diff))
    error2 = Fraction(worst, slaw.total()**2)
    assert error2 <= delta**2 + 4*delta
    print(f"Small-bias sum on GF(3)^3: {p**9} quadratics modulo constants, "
          f"worst squared phase discrepancy {error2}")


def check_multipliers():
    # An affine line and a point off it in GF(3)^3. For degree one, the
    # closure is a plane. Its mass is larger than that of the initial set.
    p = 3
    points = list(vectors(p, 3))
    bad = {(0, i, 0) for i in range(p)} | {(1, 0, 0)}
    def ev(v, x):
        return (v[0]+sum(a*b for a, b in zip(v[1:], x))) % p
    forms = [v for v in vectors(p, 4) if not any(ev(v, x) for x in bad)]
    closure = {x for x in points if not any(ev(v, x) for v in forms)}
    assert len(forms) == p and len(closure) == p*p and bad < closure
    for x in points:
        assert sum(bool(ev(v, x)) for v in forms) == (0 if x in closure else 2)
    tests = 0
    for changes in vectors(p, len(bad)):
        modified = dict(zip(sorted(bad), changes))
        for x in points:
            base = int(x[0] == 0 and x[1] == x[2])
            actual = modified.get(x, base)
            assert all((ev(v, x)*(actual-base)) % p == 0 for v in forms)
            tests += 1
    print(f"Multipliers on GF(3)^3: {tests} point checks, "
          f"{len(bad)} changed positions, closure size {len(closure)}")


def check_walsh():
    def bit(v, p):
        return (v & p).bit_count() & 1
    def sign(v, p):
        return 1-2*bit(v, p)
    pairs = {}
    for label in range(3):
        for p in range(4, 8):
            c = [bit(v, 4+label) for v in range(8)]
            value = sum(c[u]*c[v]*sign(u ^ v, p) for u, v in vectors(8, 2))
            assert value == 16*(p == 4+label)
            pairs[label, p] = value
    for colors in vectors(3, 8):
        energies = [sum(pairs[i, p] for i in colors) for p in range(4, 8)]
        assert sum(energies) == 8*64//4 and energies[3] == 0
        assert energies[:3] == [16*colors.count(i) for i in range(3)]
    print(f"First Walsh comparison: all {3**8} three-colorings of an eight-point tail")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_moment_ranks()
    check_degree()
    check_curve()
    check_small_bias()
    check_multipliers()
    check_walsh()
