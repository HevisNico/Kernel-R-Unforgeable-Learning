"""Finite checks for Sharp parity bias in random local functions.

Python 3.10+ and the standard library. The asymptotic claims are proved
in main.tex. The final table uses integer counts through 10**8 and
outward-rounded Decimal bounds above it. The Poisson predictions and
ratios use floating point.
"""

from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, exp, log, pi, sqrt, cosh, sinh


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
    for k in (3, 5, 8, 10):
        lower, upper = alpha_bounds(k)
        scaled = int(lower * 10**10)
        check(int(upper * 10**10) == scaled, k)
        check(F(k-1, k) < lower < upper < 1, k)
        print(f"{decimal_string(scaled, 10)} < alpha_{k} "
              f"< {decimal_string(scaled+1, 10)}")
    check(alpha_bounds(8)[0] > F(99, 100), "alpha_8")
    check(alpha_bounds(3)[0] > F(2, 3), "quadratic density")


def log_bounds(x, terms=120):
    """Bound log(x) for rational 0 < x <= 1 by the atanh series."""
    check(0 < x <= 1, x)
    y = (1-x)/(1+x)
    partial = sum(2 * y**(2*i+1)/(2*i+1) for i in range(terms))
    error = 2 * y**(2*terms+1) / ((2*terms+1)*(1-y*y))
    return -partial-error, -partial


def entropy_bounds(p):
    a, b = log_bounds(p)
    c, d = log_bounds(1-p)
    return -p*b-(1-p)*d, -p*a-(1-p)*c


def mixed_lengths():
    e = exponential_bounds(F(1))[0]
    check(3*e > 8, "boundary ratio")
    check(1-F(7)/(e**7-1) > F(99, 100), "large k")
    p = F(99, 100)*F(985, 1000)
    check(p > F(975, 1000), p)
    x = F(78, 10)
    small = 1/exponential_bounds(x)[0]
    check(small < F(1, 800), small)
    bound = 1/exponential_bounds(x/5)[0] / (F(4, 5)**2*(1-(1+x)*small))
    check(bound < F(34, 100) < 12*F(97, 100)/25, "central")
    check(8**4 * F(15, 100)**3 / e**3 < F(7, 10), "left tail")
    rate = entropy_bounds(F(82, 100))[1]
    check(-log_bounds(F(1, 2))[1]-entropy_bounds(F(95, 100))[1] > rate,
          "right tail, signs")
    check(-8*F(82, 100)*log_bounds(F(9, 10))[1] > rate,
          "right tail, central part")
    print("Rational inequalities for the mixed-length estimate verified.")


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


def masks(n, a):
    return [sum(1 << i for i in edge) for edge in combinations(range(n), a)]


def transform(vector):
    out = list(vector)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2*step):
            for i in range(start, start+step):
                x, y = out[i], out[i+step]
                out[i], out[i+step] = x+y, x-y
        step *= 2
    return out


def spectra():
    size = 1 << 11
    old, new, best = [], [], []
    for z in range(size):
        linear = (z & 31).bit_count()
        xs = [(z >> (5+2*i)) & 1 for i in range(3)]
        ys = [(z >> (6+2*i)) & 1 for i in range(3)]
        pairs = [x ^ y for x, y in zip(xs, ys)]
        old.append((-1)**(linear+sum(x*y for x, y in zip(xs, ys))))
        new.append((-1)**(linear+sum(xs)+comb(sum(pairs), 2)))
        # The last y slot now contributes the sixth independent linear bit.
        best.append((-1)**(linear+ys[2]+xs[0]+xs[1]+pairs[0]*pairs[1]
                           +(pairs[0]+pairs[1])*xs[2]))
    for sign, weight, count, magnitude in ((old, 5, 64, 256),
                                            (new, 8, 4, 1024),
                                            (best, 8, 4, 1024)):
        spectrum = [(i.bit_count(), abs(v)) for i, v in enumerate(transform(sign)) if v]
        check(len(spectrum) == count and min(w for w, _ in spectrum) == weight,
              "minimum weight")
        check({v for _, v in spectrum} == {magnitude}, "amplitudes")
        if sign is new:
            check({w for w, _ in spectrum} == {8}, "equal weights")
        if sign is best:
            check(sorted(w for w, _ in spectrum) == [8, 8, 9, 9], "weights of Q")
        print(f"Walsh spectrum: minimum weight {weight}, {count} coefficients, "
              f"{sum(w == weight for w, _ in spectrum)} at minimum, "
              f"magnitude {F(magnitude, size)}")


def locality():
    graphs = total = 0
    for d in range(2, 6):
        edges = masks(d, 2)
        words = range(1 << d)
        for mask in range(1 << len(edges)):
            graph = [edge for i, edge in enumerate(edges) if mask >> i & 1]
            h = min(x.bit_count() for x in words if all(x & edge for edge in graph))
            sign = [(-1)**sum(x & edge == edge for edge in graph) for x in words]
            support = [i for i, value in enumerate(transform(sign)) if value]
            for linear in words:
                weight = min((linear ^ i).bit_count() for i in support)
                if h >= 2:
                    check(weight <= d-1-(h+1)//2, (d, graph, linear))
                total += 1
            graphs += 1
    print(f"Cover and Walsh inequality: {graphs} graphs, {total} linear parts.")
    for d in range(8, 1001):
        D = (4*(d-3))//5
        ell = 1+(D+3)//4
        h = 2*ell-2
        check(d-ell >= D+2 and 2*h >= D and d-2*ell >= 4, d)
        check(D+(D+3)//4 <= d-3 < D+1+(D+4)//4, d)
        check(ell >= 3 or d < 10, d)
    print("Locality parameters checked for 8 through 1000.")


def sharp_eleven():
    """Enumerate graphs directly, without assuming multipartite structure.

    The proof excludes k > 6 by the average Walsh weight. Require all k
    vertices to be active. A missing linear term on an isolated slot
    reduces every weight by one, so testing all such terms present also
    bounds the cases with missing terms.
    """
    graphs = active = shifts = 0
    cases = Counter()
    for k in range(2, 7):
        words = range(1 << k)
        pairs = masks(k, 2)
        for mask in range(1 << len(pairs)):
            graphs += 1
            edges = [e for j, e in enumerate(pairs) if mask >> j & 1]
            neighbours = [sum(e ^ (1 << i) for e in edges if e >> i & 1)
                          for i in range(k)]
            if 0 in neighbours:
                continue
            active += 1
            if any(all(e & cover for e in edges) for cover in pairs):
                continue
            sign = [(-1)**sum(x & e == e for e in edges) for x in words]
            support = [i for i, v in enumerate(transform(sign)) if v]
            # Distance to the support under each linear translation.
            # A single mask of smaller weight suffices for elimination.
            for linear in words:
                shifts += 1
                if any((linear ^ i).bit_count() < k-3 for i in support):
                    continue
                weights = tuple(sorted(11-k+(linear ^ i).bit_count() for i in support))
                check(weights[0] == 8 and len(support) == 4, (edges, weights))
                parts = [sum(1 << i for i, x in enumerate(neighbours) if x == h)
                         for h in set(neighbours)]
                check(sorted(x.bit_count() for x in parts) == [k-4, 2, 2], edges)
                check(all((p & neighbours[i]) == 0 and
                          (p | neighbours[i]) == (1 << k)-1
                          for p in parts for i in range(k) if p >> i & 1), edges)
                check(all((p & linear).bit_count() == 1 for p in parts
                          if p.bit_count() == 2), (edges, linear))
                cases[weights] += 1
    check(cases == {(8, 8, 9, 9): 120, (8, 8, 8, 8): 120}, cases)
    print(f"Eleven slots: {graphs} graphs, {active} without isolated vertices, "
          f"{shifts} linear parts with cover number at least three.")
    for weights in sorted(cases):
        print(f"Weights {weights}: {cases[weights]} cases.")
    # The five-cycle inequality follows by its tangent on [0,1].
    z = F(5, 6)
    value = 6+z**4-8*z+2*z**6
    derivative = 4*z**3-8+12*z**5
    check(min(value-derivative*z, value+derivative*(1-z)) > 0, "tangent")
    e_lo, e_hi = exponential_bounds(1)
    check((e_hi/16)**3*F(3, 2) < F(1, 5)**3, "rank budget")
    check(2*F(2, 5)**3/3 < F(43, 1000), "cover mean")
    check(F(5, 6)*e_hi*(F(36, 100)/e_lo)**3*e_hi**3 < F(106, 1000), "six slots")
    print("Rational inequalities for the sharp eleven-slot constant verified.")


def overlaps():
    """Count directly by binary convolution, then by a two-character sum."""
    cases = 0
    for n, a in ((6, 3), (7, 4), (8, 5)):
        edges = masks(n, a)
        words = range(1 << n)
        hist = [[int(x == 0) for x in words]]
        for _ in range(6):
            hist.append([sum(hist[-1][x ^ edge] for edge in edges)
                         for x in words])
        phi = transform([int(x in edges) for x in words])
        for t in (2, 4, 6):
            check(hist[t][0] * (1 << n) == sum(v**t for v in phi), (n, t))
            for common in range(t+1):
                rest = t-common
                direct = sum(hist[common][x]*hist[rest][x]**2 for x in words)
                fourier = sum((phi[x]*phi[y])**rest * phi[x ^ y]**common
                              for x in words for y in words)
                check(direct * (1 << (2*n)) == fourier, (n, a, t, common))
                cases += 1
    print(f"One- and two-cover identities verified for {cases} overlap cases.")


def span(rows):
    basis = {}
    indices = []
    for i, word in enumerate(rows):
        while word:
            lead = word.bit_length()-1
            if lead not in basis:
                basis[lead] = word
                indices.append(i)
                break
            word ^= basis[lead]
    return indices, sorted(basis)


def restriction(word, indices):
    return sum(((word >> i) & 1) << j for j, i in enumerate(indices))


def matrix_checks():
    """Test the basis description and the factor of two by enumeration."""
    count = 0
    for mat in product(range(16), repeat=3):
        rows, pivots = span(mat)
        image = {0}
        for i in rows:
            image |= {x ^ mat[i] for x in image}
        lut = {restriction(w, pivots): w for w in image}
        check(len(lut) == 1 << len(rows), mat)
        check(all(lut[restriction(w, pivots)] == w for w in mat), mat)
        transpose = [sum(((v >> j) & 1) << i for i, v in enumerate(mat))
                     for j in range(4)]
        for u, v, w in product((0, 1), repeat=3):
            block = [2*u+4*v, u+4*w, v+2*w]
            polar = [h ^ (e << 3) for h, e in zip(block, mat)] + transpose
            check(len(span(polar)[0]) >= 2*len(rows), (mat, block))
            count += 1
    print(f"Basis reconstruction and rank bound verified on {count} block matrices.")


def restriction_checks():
    """Check the support implication after restriction, including exceptions.

    On five bits take every multiset of three rows with one product and
    one linear slot. Fix bits 0 and 1, and evaluate all eight completions.
    """
    n, fixed = 5, 3  # bit mask for the first two positions
    rows = [(edge, one) for edge in masks(n, 2) for one in masks(n, 1)
            if not edge & one]
    tests = 0
    for sample in combinations_with_replacement(rows, 3):
        for bits in range(4):
            vector, ignored = 0, fixed
            for edge, one in sample:
                if (edge & fixed).bit_count() != 1:
                    ignored |= edge | one
                    continue
                vector ^= one
                if edge & bits:
                    vector ^= edge & ~fixed
            signs = []
            for rest in range(8):
                seed = (rest << 2) | bits
                value = sum((seed & edge == edge) + bool(seed & one)
                            for edge, one in sample)
                signs.append((-1)**value)
            for i in range(3):
                if not (ignored >> (i+2)) & 1:
                    slope = (-1)**((vector >> (i+2)) & 1)
                    check(all(signs[x ^ (1 << i)] == signs[x]*slope
                              for x in range(8)), (sample, bits, i))
            check(not sum(signs) or not (vector & ~ignored), (sample, bits))
            tests += 1
    print(f"Restriction and exceptional-slot bound verified on {tests} cases.")


def transitions(n, a, b, t, limit):
    """One row, grouped by the size of the odd support outside the endpoints."""
    v = 2*b*t
    inside = v-2*b
    outside = n-v
    check(outside >= 0 and n >= a+2*b, (n, a, b, t))
    # Cache the row transition counts at each odd support size.
    table = []
    for odd in range(min(outside, limit)+1):
        choices = Counter()
        for h in range(a+1):
            for i in range(a-h+1):
                ways = comb(inside, h)*comb(odd, i)*comb(outside-odd, a-h-i)
                if ways:
                    choices[odd+a-h-2*i] += ways
        check(sum(choices.values()) == comb(n-2*b, a), odd)
        table.append(list(choices.items()))
    return table


def conditional_count(n, a, b, t):
    """Count linear lists for specified pairwise disjoint product endpoints."""
    table = transitions(n, a, b, t, a*t)
    hist = {0: 1}
    for _ in range(t):
        new = Counter()
        for odd, count in hist.items():
            for end, ways in table[odd]:
                new[end] += count*ways
        hist = new
    total = comb(n-2*b, a)**t
    check(sum(hist.values()) == total, (n, a, b, t))
    return hist[0], total


def midpoint_bounds(n, m, a, b, t):
    """Enclose the conditional mean by splitting the rows into two halves.

    Given disjoint endpoints, each row has the same number of available
    inside labels, and all outside labels are symmetric. Two half-sums
    cancel iff they have exactly the same outside support. For size j the
    two counts therefore multiply and are divided by binom(outside, j).
    Use only sums and products of nonnegative terms and divisions by exact
    positive integers, so a single rounding direction gives a valid bound.
    """
    half = t//2
    outside = n-2*b*t
    limit = min(outside, a*half)
    table = transitions(n, a, b, t, limit)
    # The shorter half has at most a*half odd positions. A larger state
    # can occur only on the last step of the longer half and cannot match.
    # Convert the exact integer weights once, independently of precision.
    weights = [[(end, Decimal(ways)) for end, ways in row if end <= limit]
               for row in table]
    supports = Decimal(comb(m, t))
    total = Decimal(comb(n-2*b, a)**t)

    def evaluate(direction):
        with localcontext() as ctx:
            ctx.prec = 32
            ctx.rounding = direction
            vector = [Decimal(1)]
            for step in range(1, t-half+1):
                if step == half+1:
                    left = vector
                result = [Decimal(0)]*(min(limit, step*a)+1)
                for value, row in zip(vector, weights):
                    for end, ways in row:
                        result[end] += value*ways
                vector = result
            if t % 2 == 0:
                left = vector
            check(len(left) == len(vector) == limit+1, "midpoint length")
            good = Decimal(0)
            reciprocal = Decimal(1)
            for j, (x, y) in enumerate(zip(left, vector)):
                if j:
                    reciprocal = reciprocal*j/(outside-j+1)
                good += x*y*reciprocal
            return good*supports/total

    lo, hi = evaluate(ROUND_FLOOR), evaluate(ROUND_CEILING)
    check(0 <= lo <= hi and hi-lo <= Decimal("1e-22")*hi, (n, t, lo, hi))
    check(f"{lo:.8f}" == f"{hi:.8f}", ("uncertain displayed mean", n, t))
    return lo, hi


def truth_tables():
    """Compute full parity signs from the seed bits without linear algebra."""
    cases = 0
    for n, a, b, t in ((9, 2, 1, 3), (10, 3, 1, 3), (13, 5, 3, 2)):
        q = []
        for x in range(1 << n):
            value = sum((x >> (2*i)) & (x >> (2*i+1)) & 1 for i in range(b*t))
            q.append((-1)**value)
        totals = transform(q)
        lists = [[z for z in masks(n, a) if not z & (((1 << (2*b))-1) << (2*b*i))]
                 for i in range(t)]
        good = count = 0
        for rows in product(*lists):
            mask = 0
            for z in rows:
                mask ^= z
            inside = mask < (1 << (2*b*t))
            check(abs(totals[mask]) == (int(inside) << (n-b*t)), rows)
            good += inside
            count += 1
        check((good, count) == conditional_count(n, a, b, t), (good, count))
        lo, hi = midpoint_bounds(n, t, a, b, t)
        check(F(lo) <= F(good, count) <= F(hi), (lo, hi))
        cases += count
    print(f"Conditional counts verified against truth tables on {cases} lists.")


def window():
    """Conditional first moments compared with the moving Poisson means."""
    a, b = 5, 3
    c = exp(1) * 3**(2/3) / 5**(5/3)
    lam = 2*b*sqrt(5)*c**1.5
    weights = [exp(-2)*g(lam)/sqrt(pi) for g in (cosh, sinh)]
    print(f"C_Q={exp(1)*(3/2)**(1/3)/16:.10f}")
    print(f"C_star={exp(1)*(3/4)**(1/3)/16:.10f}  "
          f"even fraction={1/cosh(lam):.10f}")
    print(f"C={c:.10f}  3C={3*c:.10f}  Lambda={lam:.10f}")
    print(f"A_even={weights[0]:.10f}  A_odd={weights[1]:.10f}")
    print("Conditional on disjoint product endpoints for each specified support.")
    print("Integer counts through 10^8. Directed decimal bounds agree at 8 places.")
    print("The last column uses the finite-size mean in Section 7.1.")
    print("n               t   conditional mean    Poisson mean    ratio   adjusted ratio")
    for power in range(5, 12):
        n = 10**power
        m = n*n//3
        scale = exp(1)/5**(5/3) * (n**2.5/m)**(2/3)
        y = scale+log(scale)/3
        for t in (int(y), int(y)+1):
            lo, hi = midpoint_bounds(n, m, a, b, t)
            if power <= 8:
                good, total = conditional_count(n, a, b, t)
                mean = F(comb(m, t)*good, total)
                check(F(lo) <= mean <= F(hi), ("midpoint", n, t))
            predicted = weights[t % 2]*exp(1.5*(t-y))
            ratio = float(lo)/predicted
            check(f"{ratio:.5f}" == f"{float(hi)/predicted:.5f}", (n, t))
            moving = 2*b*sqrt(5*t/n)*t
            adjusted = (exp(-2+1.5*t*log(t/scale))/sqrt(pi*t)
                        * (cosh, sinh)[t % 2](moving))
            print(f"{n:<12} {t:>4}   {lo:>16.8f}    "
                  f"{predicted:>12.8f}    {ratio:.5f}          "
                  f"{float(lo)/adjusted:.5f}")


if __name__ == "__main__":
    thresholds()
    mixed_lengths()
    derivative_identity()
    spectra()
    locality()
    sharp_eleven()
    overlaps()
    matrix_checks()
    restriction_checks()
    truth_tables()
    window()
