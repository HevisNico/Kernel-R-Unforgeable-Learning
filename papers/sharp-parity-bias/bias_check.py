"""Finite checks for Sharp parity bias in random local functions.

Python 3.10+ and the standard library. The asymptotic claims are proved
in main.tex. The finite counts below use exact arithmetic. Only the last
display uses floating point to evaluate limiting predictions and ratios.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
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
    # Every active rank-two form corresponds to nonzero two-bit labels.
    # Label permutations give the same graph.
    count = 0
    cases = Counter()
    for k in (3, 4, 5, 6):
        words = range(1 << k)
        for classes in product(range(3), repeat=k):
            if classes[0] != 0 or 1 not in classes:
                continue
            if 2 in classes and classes.index(2) < classes.index(1):
                continue
            edges = [(1 << i) | (1 << j) for i, j in combinations(range(k), 2)
                     if classes[i] != classes[j]]
            if k-max(Counter(classes).values()) < 3:
                continue
            support = [i for i, v in enumerate(transform(
                [(-1)**sum(x & edge == edge for edge in edges) for x in words])) if v]
            check(len(support) == 4, "rank two")
            for linear in words:
                weights = tuple(sorted(11-k+(i ^ linear).bit_count() for i in support))
                count += 1
                if weights[0] >= 8:
                    check(weights[:2] == (8, 8), (classes, weights))
                    cases[weights] += 1
    check((8, 8, 9, 9) in cases and (8, 8, 8, 8) in cases, cases)
    print(f"Rank-two graphs with cover number at least three: {count} linear parts.")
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


def conditional_count(n, a, b, t):
    """Count linear lists for specified pairwise disjoint product endpoints."""
    v = 2*b*t
    inside = v-2*b
    outside = n-v
    check(outside >= 0 and n >= a+2*b, (n, a, b, t))
    # Cache the row transition counts at each odd support size.
    table = []
    for odd in range(min(outside, a*t)+1):
        choices = Counter()
        for h in range(a+1):
            for i in range(a-h+1):
                ways = comb(inside, h)*comb(odd, i)*comb(outside-odd, a-h-i)
                if ways:
                    choices[odd+a-h-2*i] += ways
        check(sum(choices.values()) == comb(n-2*b, a), odd)
        table.append(list(choices.items()))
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
        cases += count
    print(f"Conditional counts verified against truth tables on {cases} lists.")


def window():
    """Exact conditional expectations compared with the asymptotic formula."""
    a, b = 5, 3
    c = exp(1) * 3**(2/3) / 5**(5/3)
    lam = 2*b*sqrt(5)*c**1.5
    weights = [exp(-2)*g(lam)/sqrt(pi) for g in (cosh, sinh)]
    print(f"C_Q={exp(1)*(3/2)**(1/3)/16:.10f}")
    print(f"C_star={exp(1)*(3/4)**(1/3)/16:.10f}  "
          f"even fraction={1/cosh(lam):.10f}")
    print(f"C={c:.10f}  3C={3*c:.10f}  Lambda={lam:.10f}")
    print(f"A_even={weights[0]:.10f}  A_odd={weights[1]:.10f}")
    print("n           t      conditional mean    Poisson mean    ratio")
    for n in (10**5, 10**6, 10**7, 10**8):
        m = n*n//3
        scale = exp(1)/5**(5/3) * (n**2.5/m)**(2/3)
        y = scale+log(scale)/3
        for t in (int(y), int(y)+1):
            good, total = conditional_count(n, a, b, t)
            mean = comb(m, t)*good / total
            predicted = weights[t % 2]*exp(1.5*(t-y))
            print(f"{n:<11} {t:>3}    {mean:>16.8f}    "
                  f"{predicted:>12.8f}    {mean/predicted:.5f}")


if __name__ == "__main__":
    thresholds()
    mixed_lengths()
    derivative_identity()
    spectra()
    locality()
    sharp_eleven()
    overlaps()
    matrix_checks()
    truth_tables()
    window()
