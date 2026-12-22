"""Kernel R. Finite checks for the paper. Python 3.10+ and the standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import fsum, isclose, log, log2, prod

P = F(1, 10)
ELL = log2((1 - P) / P)
GAMMA = float(F(1, 2) - P) * ELL


def check(ok):
    if not ok:
        raise AssertionError("finite check failed")


def close(x, y):
    check(isclose(x, y, rel_tol=1e-10, abs_tol=1e-11))


def entropy(q, alpha=1):
    if alpha == 1:
        return -fsum(float(t)*log2(t) for t in q if t)
    if alpha == float('inf'):
        return -log2(max(q))
    return log2(fsum(float(t)**alpha for t in q))/(1-alpha)


def div(q, u):
    return fsum(float(a)*log2(a/b) for a, b in zip(q, u) if a)


def project(x, sites):
    return tuple((x >> i) & 1 for i in sites)


def word(rows, u):
    return sum(((row & u).bit_count() % 2) << j for j, row in enumerate(rows))


def flips(n, p=P):
    return [p**h * (1-p)**(n-h) for h in (v.bit_count() for v in range(1 << n))]


def mixture(rows, d, w):
    n = len(rows)
    e = flips(n)
    masks = [word(rows, u) for u in range(1 << d)]
    return [(1-w)/(1 << n) + w*sum(e[z ^ v] for v in masks)/(1 << d)
            for z in range(1 << n)]


def check_blocks():
    # One input per output. Exact residual law including final errors.
    rows = list(range(8, 16))
    m = len(rows)
    fair = [F(1, 1 << m)]*(1 << m)
    for w in (F(1), F(1, 128)):
        q = mixture(rows, 4, w)
        check(sum(q) == 1)
        for subset in combinations(range(m), 2):
            law = Counter()
            for v, prob in enumerate(q):
                law[project(v, subset)] += prob
            check(len(law) == 4 and set(law.values()) == {F(1, 4)})
        mem = (m-entropy(q))/(2*m)
        arrow = (div(q, fair)+div(fair, q))/(2*m)
        # Direct expectation over the two independent residuals.
        qq = [float(t) for t in q]
        direct = fsum(a*log2(a/b) for a in qq for b in qq)/(2*m*len(q))
        close(direct, arrow)
        close(mem, div(q, fair)/(2*m))
        print(f"16 sites, 28 pairs, w={w}, M={mem:.9f}, sigma={arrow:.9f}")

    # Three blocks of three inputs. Query every four inputs and all outputs.
    def parity(x):
        return sum((((x >> (3*j)) & 7).bit_count() % 2) << j for j in range(3))

    samples = [(x, parity(x) ^ (7*u)) for x in range(512) for u in range(2)]
    sets = list(combinations(range(9), 4))
    check(len(sets) == 126)
    for subset in sets:
        law = Counter((project(x, subset), y) for x, y in samples)
        check(len(law) == 128 and set(law.values()) == {8})
    q = mixture([1, 1, 1], 1, F(1))
    print(f"12 sites, 126 input sets, M={(3-entropy(q))/12:.9f}")


def stationary(kernel):
    """Solve mu P = mu with one normalization equation over the rationals."""
    n = len(kernel)
    a = [[kernel[j][i] - (j == i) for j in range(n)] + [F(0)]
         for i in range(n-1)] + [[F(1)]*(n+1)]
    for i in range(n):
        pivot = next(j for j in range(i, n) if a[j][i])
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [v - a[j][i]*b for v, b in zip(a[j], a[i])]
    mu = [row[-1] for row in a]
    check(sum(mu) == 1 and min(mu) > 0)
    check(all(sum(mu[i]*kernel[i][j] for i in range(n)) == mu[j] for j in range(n)))
    return mu


def joint(maps, weights, p):
    # At a site, 0,1 are constants and 2,3 are copy and complement.
    n = len(maps[0])
    words = range(1 << n)
    err = flips(n, p)
    def apply(f, x):
        return sum((a if a < 2 else ((x >> i) ^ a) & 1) << i
                   for i, a in enumerate(f))
    kernels = [[[err[apply(f, x) ^ y] for y in words] for x in words] for f in maps]
    kernel = [[sum(w*K[x][y] for w, K in zip(weights, kernels)) for y in words]
              for x in words]
    check(all(sum(row) == 1 for row in kernel))
    mu = stationary(kernel)
    pairs = {(x, y): mu[x]*kernel[x][y] for x in words for y in words}
    sigma = fsum(float(z)*log2(z/pairs[y, x]) for (x, y), z in pairs.items())/n
    return sigma, pairs, kernels, kernel, mu


def check_lifts():
    # No observation assumption. Test both mixture bounds on biased chains.
    family = list(product(range(4), repeat=2))
    largest = 0.0
    count = 0
    biased = 0
    for p in (F(1, 20), F(1, 10), F(1, 4)):
        ell = log2((1-p)/p)
        gamma = float(F(1, 2) - p) * ell
        for f, g in combinations(family, 2):
            for w in (F(1, 5), F(1, 2), F(4, 5)):
                weights = [w, 1-w]
                maps = [f, g]
                sigma, pairs, ks, kernel, mu = joint(maps, weights, p)
                # Compare reverse likelihoods using each sampled map,
                # independently of the one-site sign calculation in the proof.
                now = fsum(float(mu[x]*a*K[x][y])*log2(K[x][y]/K[y][x])
                           for a, K in zip(weights, ks) for x, y in pairs)/2
                log_forward = -2*entropy([p, 1-p])
                old_log = fsum(float(a*sum(mu[v]*K[v][x] for v in range(4))
                                     *kernel[x][y])*log2(K[y][x])
                               for a, K in zip(weights, ks) for x, y in pairs)
                old = (log_forward-old_log)/2
                r = float(sum(a*sum(v < 2 for v in h)
                              for a, h in zip(weights, maps))/2)
                check(-1e-10 <= sigma <= min(now, old)+1e-10)
                check(now <= r*gamma + 1e-10)
                check(old <= (1-r)*gamma + 1e-10)
                check(sigma <= gamma/2 + 1e-10)
                largest = max(largest, sigma/gamma)
                count += 1
                biased += int(len(set(mu)) > 1)
    check(count == 1080 and 0 < biased < count)
    print(f"Edgeless, {count} map mixtures, {biased} nonuniform stationary laws, "
          f"max sigma/Gamma={largest:.9f}")


def check_reversal():
    # R=0, K=1, k=2, t=2. I consists of one site, L of two.
    maps = [(0, 3, 0), (1, 0, 2), (2, 1, 3), (3, 2, 1)]
    weights = [F(i, 10) for i in range(1, 5)]
    sigma, pairs, kernels, kernel, _ = joint(maps, weights, P)
    n = 3
    sites = range(n)
    subsets = list(combinations(sites, 2))
    delta = F(0)
    for idx in subsets:
        law = Counter()
        for (x, y), v in pairs.items():
            law[project(x, idx), project(y, idx)] += v
        delta = max(delta, sum(abs(v-law[b, a]) for (a, b), v in law.items())/2)
    check(delta > 0)
    for lam in (0.25, 1., 3.):
        def phi(values, factor):
            return log2(fsum(float(w)*2**(factor*v)
                             for w, v in zip(weights, values)))/factor
        gap = 0
        for x, y in pairs:
            terms = []
            for K in kernels:
                # The pre-flip maps here are deterministic.
                row = [log2(sum(K[x][z] for z in range(8)
                                if (z ^ y) >> i & 1 == 0)/(1-P)) for i in sites]
                terms.append(row)
            scores = [fsum(row)/n for row in terms]
            true = phi(scores, lam)
            sampled = fsum(phi([(v[i]+v[j])/2 for v in terms], lam)
                           for i, j in product(sites, repeat=2))/9
            check(-1e-11 <= sampled-true <= lam*ELL**2*log(2)/16 + 1e-11)
            close(log2(kernel[x][y])/n, log2(1-P)+phi(scores, n))
            check(log2(1-P)+true <= log2(kernel[x][y])/n + 1e-11)
            gap = max(gap, sampled-true)
        capped = fsum(float(w)*min(ELL, -log2(w)/lam) for w in weights)
        check(sigma <= 2*GAMMA/3+ELL*float(delta)+capped+lam*ELL**2*log(2)/16)
        print(f"Reversal bound, lambda={lam:g}, 64 pairs, max sampling gap={gap:.9f}")


def check_large():
    # Four bits, one common bit, two halves. Enumerate J independently.
    maps = [(0, 0, 2, 2), (1, 1, 3, 3)]
    weights = [F(1, 2)]*2
    sigma, pairs, _, _, _ = joint(maps, weights, P)
    q = mixture([1]*4, 1, F(1))
    qhalf = mixture([1]*2, 1, F(1))
    reverse = [qhalf[x & 3]*qhalf[x >> 2] for x in range(16)]
    close(sigma, (-entropy(q)-fsum(float(a)*log2(b) for a, b in zip(reverse, q)))/4)
    check(0 < sigma < GAMMA/2)
    # Verify both pair maps and their reverse residuals for every four-bit word.
    def transform(x):
        def pair(u):
            return (u >> 1) | (((u >> 1) ^ u) & 1) << 1
        return pair(x & 3) | pair(x >> 2) << 2
    words = range(16)
    check(all(x ^ transform(transform(x)) == transform(x) for x in words))
    check(len({transform(x) for x in words}) == 16)
    law = {(x, y): q[y ^ transform(x)]/16 for x, y in pairs}
    residual = Counter()
    for (x, y), v in law.items():
        residual[x ^ transform(y)] += v
    check(len(residual) == 16 and set(residual.values()) == {F(1, 16)})
    path = fsum(float(v)*log2(v/law[y, x]) for (x, y), v in law.items())/4
    close(path, (-entropy(q)-fsum(log2(v) for v in q)/16)/4)
    print(f"4 sites, edgeless sigma={sigma:.9f}, path sigma={path:.9f}")


def check_prediction():
    # Enumerate all translations of a small active law and a nonuniform Q.
    rows = [1, 2, 3, 4, 5, 6]
    n = len(rows)
    size = 1 << n
    q = mixture(rows, 3, F(1, 8))
    Q = [F(2*i+1, size**2) for i in range(size)]
    check(sum(Q) == sum(q) == 1)
    for a in (0.5, 1, 2, float('inf')):
        def divergence(z, ref):
            ratios = [float(q[y ^ z]/ref[y]) for y in range(size)]
            if a == 1:
                return fsum(float(q[y ^ z])*log2(r) for y, r in enumerate(ratios))
            if a == float('inf'):
                return log2(max(ratios))
            return log2(fsum(float(v)*r**a for v, r in zip(ref, ratios)))/(a-1)
        exact = n - entropy(q, a)
        uniform = [F(1, size)]*size
        close(max(divergence(z, uniform) for z in range(size)), exact)
        check(max(divergence(z, Q) for z in range(size)) >= exact-1e-11)
    # Finite lower and upper estimates on the full translated mask example.
    n, d = 15, 4
    w = F(1, 16)
    q = mixture(list(range(1, 16)), d, w)
    for a in (2, float('inf')):
        cost = 1-entropy(q, a)/n
        c = 1-entropy([P, 1-P], a)
        penalty = 1 if a == float('inf') else a/(a-1)
        lower = c-(d + penalty*log2(1/w))/n
        check(max(0, lower) <= cost+1e-11 and cost <= c+1e-11)
        print(f"15 sites, w=1/16, alpha={a}, risk per site={cost:.9f}")


def check_signal_alphabet():
    # Proposition 13, m = 2. Compare all two-site panels and the 111 event.
    mu = [(F(0), F(1, 4)), (F(2, 3), F(3, 4))]
    nu = [(F(1, 3), F(3, 4)), (F(1), F(1, 4))]

    def word_law(mix, flips, size):
        law = {}
        for word in product((0, 1), repeat=size):
            mass = F(0)
            for bias, weight in mix:
                b = flips + (1 - 2*flips)*bias
                mass += weight*prod(b if bit else 1-b for bit in word)
            law[word] = mass
        check(sum(law.values()) == 1)
        return law

    for p in (F(0), P):
        for size in (1, 2):
            # Disjoint times are independent because the rule resets every site.
            lhs, rhs = [word_law(mix, p, size) for mix in (mu, nu)]
            check(lhs == rhs)
            check(all(lhs[x]*lhs[y] == rhs[x]*rhs[y] for x in lhs for y in lhs))
        q0, q1 = [word_law(mix, p, 3) for mix in (mu, nu)]
        event = (1, 1, 1)
        gap = q1[event] - q0[event]
        check(gap == (1-2*p)**3/18)
        if p == 0:
            check((q0[event], q1[event]) == (F(2, 9), F(5, 18)))
        print(f"2 signal values, p={p}, identical two-site panels, 111 gap={gap}")


if __name__ == "__main__":
    check_blocks()
    check_lifts()
    check_reversal()
    check_large()
    check_prediction()
    check_signal_alphabet()
    print("All finite checks passed.")
