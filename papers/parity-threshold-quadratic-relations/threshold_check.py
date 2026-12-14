"""Exact checks for When parity tests miss quadratic relations.

Run with Python 3.10+ and the standard library. The asymptotic statements
are proved in the manuscript. This file checks finite identities only.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def exponential_bounds(x, degree=64):
    """Bound exp(x) for x >= 0 by a Taylor sum and geometric tail."""
    check(0 <= x < degree + 2, x)
    term = total = F(1)
    for i in range(1, degree + 1):
        term *= F(x, i)
        total += term
    tail = term * F(x, degree + 1) / (1 - F(x, degree + 2))
    return total, total + tail


def alpha_bounds(b):
    def sign(t):
        # The sign of psi(t)-b is the sign of
        # (t-b)(exp(t)-1)+b*t.
        a, z = exponential_bounds(t)
        if (t-b)*(a-1)+b*t < 0:
            return -1
        check((t-b)*(z-1)+b*t > 0, (b, t))
        return 1

    lo, hi = F(b - 1), F(b)
    check(sign(lo) == -1 and sign(hi) == 1, b)
    for _ in range(46):
        mid = (lo + hi) / 2
        if sign(mid) > 0:
            hi = mid
        else:
            lo = mid
    low_exp = exponential_bounds(lo)[0]
    high_exp = exponential_bounds(hi)[1]
    return lo/b/(1-1/high_exp)**(b-1), hi/b/(1-1/low_exp)**(b-1)


def decimal_string(k, digits):
    return f"{k//10**digits}.{k%10**digits:0{digits}d}"


def thresholds():
    for b in (3, 4, 5):
        a, z = alpha_bounds(b)
        check(F(b-1, b) < a < z < 1, b)
        k = int(a * 10**10)
        check(int(z * 10**10) == k, b)
        print(f"b={b}  {decimal_string(k, 10)} < alpha < {decimal_string(k+1, 10)}")
    for d, rounded in ((2, 577350), (3, 316228), (4, 169031)):
        target = F(2, comb(2*d, d))
        check(F(2*rounded-1, 2000000)**2 < target <
              F(2*rounded+1, 2000000)**2, d)
        print(f"D={d}  rho = {decimal_string(rounded, 6)} (rounded)")
    check(F(1, 3) < F(2, 3)**2 and F(2, 3) < alpha_bounds(3)[0], "example")
    # At m=floor(n^2/3) the leading kernel dimension in units n^4
    # is 1/18 - 1/24 = 1/72.
    check(F(1, 2*3**2) - F(1, factorial(4)) == F(1, 72), "dimension")


def derivative_identity():
    # The unnormalised identity has separate degrees at most
    # (3, 6, 3, 2, 1) in h, v, w, y, z. A full grid proves equality.
    count = 0
    for h, v, w, y, z in product(range(4), range(7), range(4), range(3), range(2)):
        g2 = w+h*v*v
        g3 = y+3*h*v*w+h*(h-1)*v**3
        g4 = (z+4*h*v*y+3*h*w*w+6*h*(h-1)*v*v*w
              + h*(h-1)*(h-2)*v**4)
        rhs = (w*z-y*y
               + h*(3*w**3-6*v*v*w*w+2*v**4*w+v*v*z-2*v*w*y
                    + 2*(h+1)*v**3*y)
               + h**2*(v**6-3*v**4*w) + h**3*(v**4*w-v**6))
        check(g2*g4-g3*g3 == rhs, (h, v, w, y, z))
        count += 1
    e = exponential_bounds(1)[0]
    check(1/e < F(3, 8) and 4/e**2 < F(11, 20), e)
    margins = [F(5, 2)-F(41, 10)*a-3*a*ha
               for a, ha in ((F(4, 9), F(4, 9)), (F(3, 8), F(11, 20)))]
    check(margins == [F(23, 270), F(11, 32)], margins)
    print(f"Derivative identity on {count} grid points. "
          f"Lower margins {margins[0]} and {margins[1]}.")


def row_patterns():
    """All placements of four labelled triples in three bins."""
    b, m, n = 3, 4, 3
    rows = list(product(range(n), repeat=b))
    degree = [tuple(row.count(j) for j in range(n)) for row in rows]
    parity = [sum((x % 2) << j for j, x in enumerate(d)) for d in degree]
    touches = [sum(1 << j for j, x in enumerate(d) if x) for d in degree]
    groups = defaultdict(Counter)
    count = dependencies = 0
    for allocation in product(range(len(rows)), repeat=m):
        count += 1
        active = tuple(range(m))
        sums = [0]
        required = 0
        for i, k in enumerate(allocation):
            for mask in range(1 << i):
                word = sums[mask] ^ parity[k]
                sums.append(word)
                if word == 0:
                    dependencies += 1
                    required |= mask | (1 << i)
        for step in (1, 2):
            hist = [0]*n
            for i in active:
                for j, a in enumerate(degree[allocation[i]]):
                    hist[j] += a
            light = sum(1 << j for j, x in enumerate(hist) if x == 1)
            active = tuple(i for i in active
                           if (touches[allocation[i]] & light) == 0)
            remaining = tuple(allocation[i] for i in active)
            keep = sum(1 << i for i in active)
            check(required & ~keep == 0, (allocation, step, required, keep))
            degrees = tuple(sum(degree[k][j] for k in remaining) for j in range(n))
            groups[step, active, degrees][remaining] += 1
    for key, possible in groups.items():
        step, active, degrees = key
        ways = factorial(b*len(active)) // prod(factorial(x) for x in degrees)
        check(len(possible) == ways and len(set(possible.values())) == 1, key)
    print(f"Peeling on {count} allocations. All {dependencies} nonempty "
          f"dependencies survived. Uniform in {len(groups)} conditional classes.")


def root_counts():
    """Compare direct deletion and incoming support at the root on finite trees."""
    cases = changed = 0
    for depths in product(range(3), repeat=6):
        # Three triples touch bin 0. Grow a regular branch of the given
        # depth below each of their six other bins, always using new bins.
        rows = [(0, 1, 2), (0, 3, 4), (0, 5, 6)]
        fresh = 7
        for i, depth in enumerate(depths, 1):
            level = [i]
            for _ in range(depth):
                children = []
                for v in level:
                    rows.append((v, fresh, fresh + 1))
                    children.extend((fresh, fresh + 1))
                    fresh += 2
                level = children
        support = [min(depths[i:i+2]) for i in (0, 2, 4)]
        for j in (1, 2):
            counts = Counter(v for row in rows for v in row)
            rows = [row for row in rows if all(counts[v] >= 2 for v in row)]
            degree = sum(0 in row for row in rows)
            # At least two supported rows sustain one another at the root.
            incoming = sum(h >= j for h in support)
            previous = sum(h >= j-1 for h in support)
            check(max(1, degree) == max(1, incoming), (depths, j, degree))
            changed += max(1, previous) != max(1, incoming)
            cases += 1
    check(changed > 0, "round index")
    print(f"Root counts on {cases} tree/round pairs. "
          f"Using the preceding round would disagree on {changed}.")


def chosen_lists():
    """Enumerate the k=1 construction for all values of the two common terms."""
    outputs = 1 << 10
    size = 1 << 15

    def test(y):
        x1 = (y & 3).bit_count() & 1
        x2 = ((y >> 2) & 3).bit_count() & 1
        return (x1 * x2) ^ ((y >> 4).bit_count() & 1)

    for common, offset in product((0, 1), repeat=2):
        law = [0] * outputs
        for word in product((0, 1), repeat=15):
            a, b, c, d, r, s, e, f, g = word[:9]
            w = word[9:]
            terms = (a*c, a*d, b*c, b*d, e*f, e*g)
            bits = [a ^ r ^ common, b ^ r ^ common,
                    c ^ s ^ common, d ^ s ^ common]
            bits.extend(w[j] ^ w[(j+1) % 6] ^ offset ^ terms[j]
                        for j in range(6))
            y = sum(bit << i for i, bit in enumerate(bits))
            check(test(y) == e*(f ^ g), (word, y))
            law[y] += 1
        check(all(law) and sum(law) == size, "full support")
        check(all(law[y] == (16 if test(y) else 48) for y in range(outputs)),
              "conditional law")
        check(sum(abs(x - size//outputs) for x in law) == size//2,
              "total variation")
        walsh_transform(law)
        check(max(map(abs, law[1:])) == size//4, "parity bias")
    print("Chosen lists at k=1. All 131072 cases checked. Full support, "
          "parity gap 1/8, quadratic gap 1/4.")


def walsh_transform(a):
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for i in range(start, start+step):
                a[i], a[i+step] = a[i]+a[i+step], a[i]-a[i+step]
        step *= 2


def walsh():
    a = []
    for x in range(1 << 11):
        value = (x & 31).bit_count()
        value += sum((x >> j) & (x >> (j+1)) & 1 for j in (5, 7, 9))
        a.append((-1)**value)
    walsh_transform(a)
    masks = Counter(i.bit_count() for i, v in enumerate(a) if v)
    check(masks == {j+5:comb(6, j) for j in range(7)}, masks)
    check({abs(v) for v in a} == {0, 256}, "Walsh magnitudes")
    print(f"Eleven-bit example. {sum(masks.values())} nonzero Walsh coefficients, "
          f"minimum weight {min(masks)}, magnitude 1/8.")


if __name__ == "__main__":
    thresholds()
    derivative_identity()
    row_patterns()
    root_counts()
    walsh()
    chosen_lists()
