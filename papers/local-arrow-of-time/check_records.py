"""Finite audit for What does a reliable memory require? Python 3.10+.

Counts, parities, masks, and kernel checks use integers or fractions.
Entropy, oscillation, and parameter estimates use floating point.
These tests do not establish asymptotic or optimality claims.
"""
from decimal import Decimal as Dec, localcontext, ROUND_CEILING
from fractions import Fraction as Fr
from itertools import combinations
from math import ceil, e, fsum, isclose, log, log2

TOL = 1e-10


def close(a, b):
    assert isclose(a, b, rel_tol=TOL, abs_tol=TOL), (a, b)


def kl(a, b):
    """Nats."""
    return fsum(x * log(x / y) for x, y in zip(a, b) if x)


def parity(x):
    return (-1) ** x.bit_count()


def noise_counts(d, den):
    """Integer weights of independent flips at p = 1/den."""
    return [(den - 1) ** (d - z.bit_count()) for z in range(1 << d)]


def model_free():
    def entropy(row):
        return -fsum(v*log2(v) for v in row if v)

    tests = 0
    for m in (1, 2, 3):
        d = 2**m
        frames = [(a, x) for a in range(2) for x in range(d)]
        for alpha in (Fr(1, 19), Fr(1, 2), Fr(1)):
            prob = (1-alpha, alpha)
            prior = [prob[a]/d for a, _ in frames]
            for err in (Fr(0), Fr(1, 10), Fr(2, 5)):
                rows = []
                for a, x in frames:
                    word = ([1-err if y == x else err/(d-1) for y in range(d)]
                            if a else [Fr(1, d)]*d)
                    rows.append([prob[b]*word[y] for b, y in frames])
                actual = [sum(x*y for x, y in zip(prior, col))
                          for col in zip(*rows)]
                assert actual == prior and all(sum(row) == 1 for row in rows)
                wrong = sum(prior[i]*rows[i][j]
                            for i, (a, x) in enumerate(frames) if a
                            for j, (_, y) in enumerate(frames) if x != y)
                assert wrong == alpha*err
                h = fsum(x*entropy(row) for x, row in zip(prior, rows))
                fano = m - entropy([err, 1-err]) - err*log2(d-1)
                close(entropy(prior)-h, alpha*fano)
                tests += 1
    print(f"Stationary flags: {tests} exact invariance/error tests and entropy equalities.")


def read_test():
    count = 0
    for d in range(2, 5):
        n = 1 << d
        states = range(n)
        flips = noise_counts(d, 5)
        masks = [(s ^ (s << 1)) for s in range(n // 2)]
        assert sorted(masks) == [z for z in states if parity(z) == 1]
        # All d-1 projections are uniform, hence so are all smaller ones.
        for i in range(d):
            assert len({z & ~(1 << i) for z in masks}) == n // 2
        w = [sum(flips[y ^ z] for z in masks) for y in states]
        assert sum(w) == n // 2 * 5**d
        conv = [int(y == 0) for y in states]
        for t in (1, 2, 3):
            conv = [sum(conv[x] * w[x ^ y] for x in states) for y in states]
            mass = sum(conv)
            # Columns of the t-step kernel. Optimize balanced target and
            # arbitrary decoder by the Bayes rule, without a Fourier transform.
            cols = [[conv[x ^ y] for x in states] for y in states]
            best = 0
            for pos in combinations(states, n // 2):
                score = sum(abs(2 * sum(col[x] for x in pos) - mass)
                            for col in cols)
                best = max(best, score)
                count += 1
            assert Fr(best, n * mass) == Fr(3, 5) ** (d * t)
    print(f"Stationary reading: {count} balanced-target/horizon tests, exact optimum.")


def registers(den):
    """Two uniform-preserving transitions with masked caps.

    This small example tests completion and propagation, not the large
    lengths or the slack estimates of the asymptotic construction.
    """
    centers = (0, 7)
    masks = (0, 63)
    caps = [{z for z in range(64) if (z ^ c).bit_count() <= 1} for c in centers]
    candidates = [{x ^ w for x in cap for w in masks} for cap in caps]
    assert candidates[0].isdisjoint(candidates[1])
    start = [{0, 15}, {1, 14}]
    assert all(len(s) == 2 for s in start)
    assert Fr(sum(map(len, start)), 16) == 2 ** (1 - 3)
    ideal = [[Fr(int(y in a), len(a)) for y in range(64)] for a in candidates]
    uniform = Fr(1, 64)
    flips = noise_counts(6, den)
    distributions = [[Fr(int(x in a), len(a)) for x in range(16)] for a in start]
    for j, (inputs, n) in enumerate(((start, 16), (candidates, 64))):
        s = Fr(len(inputs[0]), n)
        residual = [(uniform - s * (a + b)) / (1 - 2*s)
                    for a, b in zip(*ideal)]
        outputs = []
        for row in ideal + [residual]:
            assert min(row) >= 0 and sum(row) == 1
            for i in range(6):
                assert sum(row[y] for y in range(64) if y >> i & 1) == Fr(1, 2)
            outputs.append([sum(row[z] * flips[z ^ y] for z in range(64)) / den**6
                            for y in range(64)])
        channel = [outputs[0 if x in inputs[0] else 1 if x in inputs[1] else 2]
                   for x in range(n)]
        assert all(sum(col) == n * uniform for col in zip(*channel))
        distributions = [[sum(a * b for a, b in zip(law, col))
                          for col in zip(*channel)] for law in distributions]
        hit = min(sum(dist[y] for y in correct)
                  for dist, correct in zip(distributions, candidates))
        # A miss includes abstention. Even a very small cap may miss
        # more than half the time. Check the no-flip path lower bound
        # and the full Bayes score including optimal handling of misses.
        assert hit >= Fr(den-1, den) ** (6*(j+1))
        bayes = sum(max(a, b) for a, b in zip(*distributions))/2
        assert Fr(1, 2) < bayes <= 1
        if den == 32:
            assert hit > Fr(1, 2)
        joint = [float(p / n) for row in channel for p in row]
        product = [1 / (64 * n)] * (64 * n)
        tv = 0.5 * sum(abs(a - b) for a, b in zip(joint, product))
        assert tv <= 4 * s + TOL
        jeffreys = kl(joint, product) + kl(product, joint)
        assert jeffreys <= tv * 6 * log(den-1) + TOL
        print(f"Masked cap {j+1}, p=1/{den}: worst hit {float(hit):.8f}, "
              f"Bayes {float(bayes):.8f}, "
              f"pair TV {tv:.8f}.")


def path_channel():
    """Six-site radius-one path. Nonlinear local permutation before noise.

    Independent edge signs are unbiased on odd edges and biased on even
    edges. Each adjacent fair pair is coupled to the next by a biased edge.
    """
    d = 6
    states = range(1 << d)
    flips = noise_counts(d, 3)
    counts = [0 for y in states]
    for edges in range(1 << (d-1)):
        mask = edges ^ (edges << 1)
        weight = 3 ** (2 - (edges & 0b01010).bit_count())
        for y in states:
            counts[y] += weight * flips[y ^ mask]
    # The middle bit of each triple is toggled by its two neighbors.
    def perm(x):
        return x ^ (((x & 5) == 5) << 1) ^ (((x & 40) == 40) << 4)
    assert all(perm(perm(x)) == x for x in states)
    raw = [[counts[y ^ perm(x)] for y in states] for x in states]
    total = sum(counts)
    assert all(sum(col) == total for col in zip(*raw))
    for row in raw:
        for i in range(d):
            assert 2 * sum(row[x] for x in states if x >> i & 1) == total
    return d, [[v / total for v in row] for row in raw]


def largest_sum(matrix):
    return max(max(map(sum, matrix)), max(map(sum, zip(*matrix))))


def vector_test():
    d, P = path_channel()
    n = len(P)
    states = range(n)
    bits = [1 << i for i in range(d)]
    priors = [[int(x == i) for x in states] for i in (0, 3, 7, 42)]
    for i in (7, 15, 23, 31, 63):
        priors += [[(1 + t * parity(x & i)) / n for x in states]
                   for t in (0.01, 0.5, 1)]
    weights = [(x*x + 5*x + 13) % 29 for x in states]
    priors.append([w / sum(weights) for w in weights])
    u = [1/n] * n
    outputs = [[fsum(a*b for a, b in zip(law, col)) for col in zip(*P)]
               for law in priors]
    terms = [0.] * len(priors)
    sq = [0.] * len(priors)
    max_c = max_m = 0
    for y, pi in enumerate(zip(*P)):
        close(sum(pi), 1)
        ratios = [[P[x][y ^ i] / pi[x] for x in states] for i in bits]
        for row in ratios:
            close(sum(v * b for v, b in zip(row, pi)), 1)
        cp = [[pi[x] / (pi[x] + pi[x ^ i]) for x in states] for i in bits]
        influence = [[max(abs(row[x]-row[x ^ j]) for x in states) if i != j else 0
                      for j in bits] for i, row in zip(bits, cp)]
        osc = [[max(abs(row[x]-row[x ^ j]) for x in states)
                for j in bits] for row in ratios]
        c = largest_sum(influence)
        m = largest_sum(osc)
        max_c, max_m = max(max_c, c), max(max_m, m)
        assert c < 0.5
        for index, (law, out) in enumerate(zip(priors, outputs)):
            nu = [a*b/out[y] for a, b in zip(law, pi)]
            gap = kl(nu, pi)
            v = 0
            for i, row in zip(bits, ratios):
                ratio = fsum(a*b for a, b in zip(nu, row))
                close(ratio, out[y ^ i] / out[y])
                v += (ratio-1)**2
            assert v <= m*m*gap/(2*(1-c)**2) + TOL
            terms[index] += out[y]*gap
            sq[index] += out[y]*v
    for law, out, term, s in zip(priors, outputs, terms, sq):
        loss = kl(law, u)
        retained = kl(out, u)
        close(term + retained, loss)
        assert retained <= min(s, loss/9) + TOL
    print(f"Path: {n*len(priors)} posterior tests, max row/column sums "
          f"C {max_c:.8f}, M {max_m:.8f}.")


def allocation():
    # Test the explicit sufficient inequalities on a finite parameter grid.
    # Work in log scale for very small probabilities.
    count = 0
    A = 10**17
    for p in (0.03, 0.1, 0.25, 0.4):
        q = (1-2*p)**2
        for k, m in ((1, 1), (500, 1), (1, 2000), (25, 4096)):
            for T in (1, 2, 5, 10, 30, 100):
                Dnext = A * (k+m)
                total = 0
                for j in reversed(range(T)):
                    t = T-j
                    delta = ((j+1)**-2 + t**-2) / 64
                    D = Dnext / (q*(1-4*delta))
                    N = ceil(32*D/delta)
                    total += N
                    beta2 = 2*log(2)*(1-delta)*D/N
                    L = 2 + k*log2(e*N/k)
                    assert beta2 <= delta/16
                    # Round toward more matches. The derivative of d on
                    # [0,1/2] is less than one, so rounding adds at most 2.
                    assert (1-delta)*D*(1+2*beta2)+2+log2(N+1) <= (1-delta/2)*D
                    assert m <= delta*D/2
                    assert L - q*(1-delta)**3*D <= -Dnext
                    assert -delta**2*q*beta2*N/(2*log(2)) <= log2(.005)-t
                    assert 2*m-Dnext <= log2(.005)-t
                    count += 1
                    Dnext = D
                N0 = ceil(2*Dnext)
                assert 2 + k*log2(e*N0/k) < N0-Dnext
                assert (total+N0)*q**T < 10000*A*(k+m)*(1+q)/(1-q)**3
    print(f"Global construction: {count} stage inequalities, p from .03 to .4.")


def example():
    with localcontext() as ctx:
        ctx.prec = 55
        r = Dec('0.8')
        for k, correct in ((1, 34646), (3, 260643396), (5, 1960862970835)):
            tau = r**((k+1)*10)
            blocks = (2*Dec(10).ln()/tau**2).to_integral_value(rounding=ROUND_CEILING)
            assert blocks == correct
            print(f"Example k={k}: excess {tau/2:.6E}, sufficient blocks {blocks}.")
        cost = (1 + .1*log2(.1) + .9*log2(.9)) / .8**20
        assert cost > 46.05 and 2**(1-cost) < 2**-45
        print(f"Any device: cost >= {cost:.6f} bits, eligibility <= {2**(1-cost):.6e}.")


if __name__ == "__main__":
    model_free()
    read_test()
    registers(8)
    registers(32)
    vector_test()
    allocation()
    example()
