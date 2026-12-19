"""Finite checks for The communication cost of seeing time's arrow, draft 2.
Python 3.10+ standard library. Run without -O so assertions are active.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, fsum, isclose, log2, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def finite_bounds():
    m, cols, k, b = 4096, 512, 64, 20
    # A nonempty subset of rows sums to zero with probability 2**(-cols).
    bad = F(sum(comb(m, j) for j in range(1, k + 1)), 2**cols)
    assert bad < F(1, 10**11)
    # At p=1/10 and tau=1/5 the exponent in the first term of (6)
    # is -2048/25. A positive Taylor partial sum bounds its reciprocal.
    z = 2 * m * (F(1, 5) - F(1, 10))**2
    assert z == F(2048, 25)
    term = acc = F(1)
    for j in range(1, 201):
        term *= z / j
        acc += term
    # h(1/5) = log2(5) - 8/5 < 3/4, so the second term is < 2^-512.
    assert 5**20 < 2**47 and cols - m // 4 == -512
    joint = 1 / acc + F(1, 2**512)
    assert joint < F(3, 10**36)
    assert b % 2 == 0
    gap = 2**(b // 2) * F(4, 5)**(k + 1)
    binary = F(1, 2) + gap
    assert binary < F(50052, 100000)
    print("Finite existence bounds (exact comparisons, rounded displays)")
    print(f"n = {2*m}, k = {k}, bits = {b}, p = 0.1")
    print(f"Union bound for a bad mask matrix     {float(bad):.10g}")
    print(f"Upper bound on joint error           {float(joint):.10g}")
    print(f"Upper bound on binary success        {float(binary):.12f}")


def parity(word):
    return -1 if word.bit_count() % 2 else 1


def original_cycle():
    # m=2, W={00,11}, k=1, p=1/10. Each state has three two-bit words.
    # q counts the exact mixture of the symmetric channel over W.
    m, k = 2, 1
    words = range(2**m)
    space = list(product(words, repeat=3))
    n, size = 3*m, len(space)
    q = [sum(9**(m - (w ^ u).bit_count()) for u in (0, 3)) for w in words]
    den = 2 * 10**m
    assert q == [82, 18, 18, 82] and sum(q) == den
    total = den**3

    def transition(x, y, s):
        return prod(q[y[i] ^ x[(i-s) % 3]] for i in range(3))

    def char(x, alpha):
        return prod(parity(t & a) for t, a in zip(x, alpha))

    chars = [[char(y, alpha) for y in space] for alpha in space]
    laws = {}
    for s in (0, 1, -1):
        matrix = [[transition(x, y, s) for y in space] for x in space]
        laws[s] = matrix
        assert all(sum(row) == total for row in matrix)
        assert all(sum(col) == total for col in zip(*matrix))
        # Verify P_s chi_alpha on every input, including killed characters.
        survivors, largest = set(), F(0)
        for alpha, chi in zip(space, chars):
            weight = sum(w.bit_count() for w in alpha)
            beta = tuple(alpha[(i+s) % 3] for i in range(3))
            factor = F(4, 5)**weight if all(w in (0, 3) for w in alpha) else F(0)
            if 1 <= weight <= k:
                assert factor == 0   # all one-site marginals fair for each x
            if weight and factor:
                assert beta not in survivors
                survivors.add(beta)
                largest = max(largest, factor)
            for x, row in zip(space, matrix):
                actual = sum(a*v for a, v in zip(row, chi))
                assert actual == total * factor * char(x, beta)
        assert largest == F(4, 5)**(k + 1)
    for s, matrix in laws.items():
        assert all(matrix[i][j] == laws[-s][j][i]
                   for i in range(size) for j in range(size))

    # Compute residual distributions directly under the true forward law.
    plus, minus = laws[1], laws[-1]
    for i in range(3):
        for assumed in (0, 1, -1):
            counts = [0 for _ in words]
            for x, row in zip(space, plus):
                for y, mass in zip(space, row):
                    counts[y[i] ^ x[(i-assumed) % 3]] += mass
            expected = q if assumed == 1 else [den // len(words)] * len(words)
            assert counts == [w * size * den**2 for w in expected]

    # The earlier three-word chain leaks direction at lag two.
    def square(table):
        columns = list(zip(*table))
        return [[sum(a*b for a,b in zip(row,col)) for col in columns] for row in table]
    assert square(plus) != square(minus)
    # Only the logarithms below use floating point.
    hq = -fsum((w/den) * log2(w/den) for w in q)
    cross = -fsum(log2(w/den) for w in q) / len(q)
    memory = fsum(a * log2(a*size/total) for row in plus for a in row)
    sigma = fsum(a * log2(a/b) for ri, rj in zip(plus, minus)
                 for a, b in zip(ri, rj))
    memory /= size * total * n
    sigma /= size * total * n
    assert isclose(memory, (m-hq)/m, rel_tol=0, abs_tol=1e-13)
    assert isclose(sigma, (cross-hq)/m, rel_tol=0, abs_tol=1e-13)
    print("\nEarlier cycle (three 64-by-64 transition matrices)")
    print("Stationarity, reversal, all Walsh characters and residuals verified.")
    print(f"Maximal correlation                 {float(largest):.10f}")
    print(f"Mutual information per site         {memory:.10f}")
    print(f"Reversal divergence per site        {sigma:.10f}")
    print("The cycle and its reverse have different two-step kernels.")


def link_example():
    # m=2, W={00,11}, p=1/10. Direct test of the two-word update (5).
    words = range(4)
    q = [F(sum(9**(2 - (w ^ u).bit_count()) for u in (0, 3)), 200)
         for w in words]
    assert sum(q) == 1
    z = list(product(words, repeat=2))
    n = len(z)
    p = [[q[a ^ d] / 4 for c, d in z] for a, b in z]
    assert all(sum(row) == 1 for row in p)
    assert all(sum(col) == 1 for col in zip(*p))
    assert all(sum(x*y for x, y in zip(row, col)) == F(1, n)
               for row in p for col in zip(*p))
    assert p != list(map(list, zip(*p)))
    eigen = [sum(w*parity(i & s) for i, w in enumerate(q)) for s in words]
    assert eigen == [1, 0, 0, F(16, 25)]
    hf = -fsum(float(a)*log2(a) for a in q)
    cross = -fsum(log2(a) for a in q)/4
    divergence = fsum(float(p[i][j])*log2(p[i][j]/p[j][i])/n
                      for i in range(n) for j in range(n))
    assert isclose(divergence, cross-hf, rel_tol=0, abs_tol=1e-13)
    # Count both residual laws directly, including the reset alternative.
    for model in (p, list(zip(*p)), [[F(1, n)] * n] * n):
        residuals = [sum(model[i][j] / n for i, (a, b) in enumerate(z)
                         for j, (c, d) in enumerate(z) if a ^ d == w) for w in words]
        assert residuals == (q if model is p else [F(1, 4)]*4)
    print("\nMovie construction (16-by-16 transition matrix)")
    print("Nonreversible one-step kernel, exact two-step reset.")
    print("All residual laws and the Walsh eigenvalues verified.")
    print(f"Path divergence in bits per step      {divergence:.10f}")


# A second, nonuniform example. Numerators of K and its marginal, denominator 10.
K = ((5, 1), (1, 3))
MU = (6, 4)
STATES = tuple(product(range(2), repeat=2))


def adv_one_bit(gaps, den):
    """Optimal classical Alice-to-Bob one-bit advantage, common Bob marginal.
    For the differences d_xy between the two laws, maximize
    sum_y |sum_{x in S} d_xy| / 2. A complement has the same value.
    Enumerate subsets using Gray code and keep the first row fixed.
    """
    xs, ys = (sorted({key[j] for key in gaps}) for j in [0, 1])
    rows = [[gaps[x, y] for y in ys] for x in xs]
    assert all(sum(col) == 0 for col in zip(*rows))
    assert len(rows) <= 16
    sums = [0]*len(ys)
    best = previous = 0
    for v in range(1, 1 << (len(rows)-1)):
        mask = v ^ (v >> 1)
        change = mask ^ previous
        row = rows[change.bit_length()]
        sign = 1 if mask & change else -1
        sums = [s + sign*w for s, w in zip(sums, row)]
        best = max(best, sum(map(abs, sums)))
        previous = mask
    return F(best, 2*den)


def pair_one_bit(N):
    words = list(product(range(2), repeat=N))
    den = 100**N
    diff = {(x,y): prod(10*K[a][b] for a,b in zip(x,y)) -
                   prod(MU[a]*MU[b] for a,b in zip(x,y))
            for x in words for y in words}
    return adv_one_bit(diff, den)


def check_movie(T):
    """Enumerate all paths, check the projections used in Theorem 2."""
    den = 100**(T+1)
    starts = [i for i in range(T) if i % 4 < 2]
    assert len(starts) >= (T+1)//2
    marginals = [{}, {}]
    selected = {}
    gap_fr, gap_fi, gap_ri = {}, {}, {}
    total_f, total_r, total_i = 0, 0, 0
    terms = []

    def likelihood(path):
        # Link law K/10, independent boundary entries MU/10.
        return (10**T * MU[path[0][1]] * MU[path[-1][0]]
                * prod(K[x[0]][y[1]] for x, y in zip(path, path[1:])))

    for path in product(STATES, repeat=T+1):
        f, r = likelihood(path), likelihood(path[::-1])
        i = prod(MU[a]*MU[b] for a, b in path)
        total_f += f
        total_r += r
        total_i += i
        terms.append((f/den)*log2(f/r))
        views = (path[::2], path[1::2])
        for h, view in enumerate(views):
            fr, rr, ii = marginals[h].setdefault(view, (0,0,0))
            marginals[h][view] = fr+f, rr+r, ii+i
        links = tuple((path[t][0], path[t+1][1]) if t%2 == 0
                      else (path[t+1][1], path[t][0]) for t in starts)
        fr, rr = selected.setdefault(links, (0,0))
        selected[links] = fr+f, rr+r
        if T <= 3:
            gap_fr[views] = f-r
            gap_fi[views] = f-i
            gap_ri[views] = r-i
    assert total_f == total_r == total_i == den
    assert all(f == r == i for table in marginals for f,r,i in table.values())
    assert len(selected) == 4**len(starts)
    for links, (f,r) in selected.items():
        assert f * 10**len(links) == den * prod(K[a][b] for a,b in links)
        assert r * 100**len(links) == den * prod(MU[a]*MU[b] for a,b in links)
    slope = fsum((K[a][b]/10 - MU[a]*MU[b]/100)
                 * log2(10*K[a][b]/(MU[a]*MU[b])) for a,b in STATES)
    assert isclose(fsum(terms), T*slope, rel_tol=0, abs_tol=1e-12)
    if T <= 3:
        forward = adv_one_bit(gap_fi, den)
        reverse = adv_one_bit(gap_ri, den)
        arrow = adv_one_bit(gap_fr, den)
        assert forward == reverse == pair_one_bit(T)
        assert pair_one_bit((T+1)//2) <= arrow <= 2*forward
        print(f"T = {T}, classical one-bit advantage, arrow {arrow}, independence {forward}")


if __name__ == "__main__":
    finite_bounds()
    original_cycle()
    link_example()
    print("\nNonuniform marginal test with symmetric K, mu = (0.6, 0.4)")
    for T in range(1, 8):
        check_movie(T)
    print("All paths checked through seven transitions, including retained links,")
    print("parity marginals and the log-likelihood identity (2).")
    print("Finite checks passed. They do not prove general or quantum bounds.")
