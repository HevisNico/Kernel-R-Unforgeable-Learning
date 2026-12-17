"""Finite checks for The cost of hidden memory on graphs (Python 3.10+).

Use integer counts for finite distributions, and floats for entropies and
transcendental functions. No Monte Carlo. This cannot test asymptotic claims.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, fsum, isclose, log, log2, sqrt
from pathlib import Path
import re


def same(x, y, tol=2e-11):
    assert isclose(x, y, abs_tol=tol, rel_tol=tol), (x, y)


def h(x):
    if x <= 0 or x >= 1:
        assert -1e-12 <= x <= 1 + 1e-12
        return 0.
    return -x*log2(x) - (1-x)*log2(1-x)


@lru_cache(None)
def hi(y):
    assert -1e-12 <= y <= 1 + 1e-12
    if y <= 0 or y >= 1:
        return 0. if y <= 0 else .5
    lo, up = 0., .5
    for _ in range(60):
        x = (lo+up)/2
        if h(x) < y:
            lo = x
        else:
            up = x
    return (lo+up)/2


def star(a, b):
    return a*(1-b) + b*(1-a)


def flip(p, t):
    return (1-(1-2*p)**t)/2


def F(s, p, t, b):
    assert b >= -2e-11
    if not s:
        return 0.
    return s*(1-h(star(flip(p, t), hi(max(0., 1-b/s)))))


def inverse(s, p, t, y):
    a = flip(p, t)
    z = (hi(1-y/s)-a)/(1-2*a)
    return s*(1-h(z))


def ent(counts):
    total = sum(counts)
    return -fsum((w/total)*log2(w/total) for w in counts if w)


def curves():
    count = 0
    for s, p, t, j in product((.25, .5, 1.), (.03, .1, .25), range(1, 6), range(1, 41)):
        b = s*j/40
        y = F(s, p, t, b)
        same(y, F(17*s, p, t, 17*b)/17)
        same(inverse(s, p, t, y), b)
        same(F(s, p, 2, y), F(s, p, t+2, b))
        same(F(s, p, t, 1.5*s), s*(1-h(flip(p, t))))
        assert y <= (1-2*p)**(2*t)*b+1e-12
        count += 1
    assert F(0, .1, 2, 1) == 0
    print("Scaling, inversion, saturation and iteration:", count, "profiles")

    # All three deadlines bind. Recover the budget by going backwards.
    count = 0
    for s, p, b0, b1, b2 in product((.25, .5, 1.), (.03, .1, .25),
                                    (0., .06), (.11, .16), (.22, .39)):
        budget = s*(1-h(b0))
        c = budget
        layers = []
        for t, dt, left, right in [(1, 1, b0, b1), (3, 2, b1, b2), (5, 2, b2, .5)]:
            q = flip(p, t)
            rho = s*(h(star(q, right))-h(star(q, left)))
            c = F(s, p, dt, c)-rho
            same(c, s*(1-h(star(q, right))))
            layers.append((dt, rho))
        same(c, 0.)
        u = 0.
        for dt, rho in reversed(layers):
            u = inverse(s, p, dt, rho+u)
        same(u, budget)
        assert u >= sum(rho for _, rho in layers)
        count += 1
    print("Three deadlines, forward and backward:", count, "profiles")


def figure():
    # Build p_t by composition, independently of the closed form.
    q = [0.]
    for _ in range(4):
        q.append(star(q[-1], .1))
    v = [0.5*(1-h(a)) for a in q]
    print("Half expander, full preparation, delays 1 to 4:",
          " ".join(f"{c:.9f}" for c in v[1:]))
    for t in (1, 2, 3):
        same(F(.5, .1, t, v[1]), v[t+1])
    tex = Path(__file__).with_name("bridge.tex").read_text(encoding="utf-8")
    lines = re.findall(r"^\((-?[0-9.]+),([0-9.]+)\)$", tex, re.M)
    assert len(lines) == 82
    for j, (sx, sy) in enumerate(lines):
        z = .1+.01*(j % 41)
        x = .5*(h(star(q[1], z))-h(q[2]))
        y = .5*(1-h(star(q[3], z)))
        same(float(sx), x, 5.01e-8)
        same(float(sy), y, 5.01e-8)
        same(F(.5, .1, 2, v[2]-x), y)
        if j == 15:
            extra = y/(v[4]*(1-x/v[2])) - 1
            same(inverse(.5, .1, 1, x+inverse(.5, .1, 2, y)), v[1])
            print(f"Two deadlines: rates {x:.9f}, {y:.9f}, waiting exponent "
                  f"{v[1]-x-y:.9f}, late gain {100*extra:.4f}%")
    print("Figure: both copies of all 41 points verified")


def bsc(n, a, b):
    """Integer weights of all n-bit noise vectors at probability a/b."""
    return [a**x.bit_count()*(b-a)**(n-x.bit_count()) for x in range(1 << n)]


def apply(v, rows):
    return [sum(x*y for x, y in zip(v, col)) for col in zip(*rows)]


def local():
    # Three sites. A balanced f is passed through a random parity encoding.
    # Any two ideal outputs are jointly uniform given each input. A pair
    # can serve as I in Lemma 3. One effective coordinate remains.
    states = range(8)
    subsets = [[(i >> x) & 1 for x in states] for i in range(1, 256)]
    tests = changes = 0
    for b in (4, 10):
        p = 1/b
        noise = bsc(3, 1, b)
        parity = [[z.bit_count() % 2 == i for z in states] for i in (0, 1)]
        rows = [apply(v, [[noise[z ^ y] for y in states] for z in states])
                for v in parity]
        den = 4*b**3
        assert all(sum(row) == den for row in rows)
        for row in rows:
            for i, j in combinations(range(3), 2):
                counts = [0]*4
                for y, w in enumerate(row):
                    counts[((y >> i) & 1) + 2*((y >> j) & 1)] += w
                assert counts == [den//4]*4
        for plus in combinations(states, 4):
            kernel = [rows[int(x in plus)] for x in states]
            assert apply([1]*8, kernel) == [den]*8
            for prior in subsets:
                out = apply(prior, kernel)
                assert 3-ent(out) <= F(1, p, 1, 3-ent(prior))+2e-12
                tests += 1
            # Tilt each transition by a nonconstant event on the output.
            # Check the two layer KL terms and the entropy estimate directly.
            for keep in subsets:
                inp = [1+x for x in states]
                ideals = [parity[int(x in plus)] for x in states]
                ordinary_z = apply(inp, ideals)
                chance = [sum(noise[z ^ y]*keep[y] for y in states) for z in states]
                post_z = [w*a for w, a in zip(ordinary_z, chance)]
                post_y = [w*k for w, k in zip(apply(inp, kernel), keep)]
                cx = [sum(w*a for w, a in zip(row, chance)) for row in ideals]
                post_x = [w*a for w, a in zip(inp, cx)]
                total = sum(post_x)
                assert total == sum(post_z) == sum(post_y)
                lam = log2(sum(inp)*den/total)
                de = fsum(w/total*log2(b**3/a) for w, a in zip(post_z, chance))
                dk = fsum(inp[x]*chance[z]/total*log2(4*chance[z]/cx[x])
                          for x in states for z in states if ideals[x][z])
                dx = fsum(w/total*log2(a*sum(inp)/total) for w, a in zip(post_x, cx))
                same(lam, dx+dk+de)
                rhs = (F(1, p, 1, 3-ent(post_x)) + 2*dk + de
                       + log2(b-1)*sqrt(3*max(0., de)*log(2)/2))
                assert 3-ent(post_y) <= rhs+2e-12
                changes += 1
    print("All 70 balanced three-bit functions at two noise rates")
    print("Localized one-step entropy bounds:", tests)
    print("Output selections, KL chain rule and perturbed bounds:", changes)


def rotate(x):
    return ((x & 27) << 1) | ((x & 36) >> 2)


def parity_pair(x, bit):
    return ((x ^ (x >> 3)) >> bit) & 1


def dynamics():
    # W consists of two identical triples. Each site is fair and rotation
    # maps W onto itself. Exact integer transition counts for p = 1/10.
    states = range(64)
    W = [v | (v << 3) for v in range(8)]
    assert sorted(map(rotate, W)) == W
    assert len(set(map(rotate, states))) == 64
    for v in states:
        assert rotate(rotate(rotate(v))) == v
    noise = bsc(6, 1, 10)
    mixed = [sum(noise[w ^ x] for w in W) for x in states]
    den = 8*10**6
    assert sum(mixed) == den
    count = 0
    sigmas = []
    for move in (lambda x: x, rotate):
        rows = [[mixed[move(x) ^ y] for y in states] for x in states]
        assert apply([1]*64, rows) == [den]*64
        for row in rows:
            for j in range(6):
                assert sum(row[y] for y in states if y & (1 << j)) == den//2
        sigma = fsum(rows[x][y]*log2(rows[x][y]/rows[y][x])
                     for x in states for y in states)/(64*den*6)
        sigmas.append(sigma)
        assert sigma <= .4*log2(9)
        curves_t = [[int(x == z) for z in states] for x in states]
        perm = list(states)
        for t in (1, 2, 3):
            curves_t = [apply(row, rows) for row in curves_t]
            perm = list(map(move, perm))
            # The probability that an odd number of t flips occurred.
            a = sum(comb(t, j)*9**(t-j) for j in range(1, t+1, 2))
            agg = bsc(6, a, 10**t)
            expect = [8**(t-1)*sum(agg[w ^ v] for w in W) for v in states]
            for x, row in enumerate(curves_t):
                assert row == [expect[perm[x] ^ y] for y in states]
                count += len(row)
            mi = 6-ent(curves_t[0])
            assert F(6, .1, t, 6)-3-1e-12 <= mi <= F(6, .1, t, 6)+1e-12
        # The waiting event fixes the third parity to zero. The first
        # two parities specify the two messages. Decode after 1 and 3.
        union = set()
        for early, late in product(range(2), repeat=2):
            leaf = [(early | (late << 1)) ^ w for w in W]
            assert not union.intersection(leaf)
            union.update(leaf)
            assert all(sum((x >> j) & 1 for x in leaf) == 4 for j in range(6))
            for x in leaf:
                first = [w if parity_pair(y, move(1).bit_length()-1) == early else 0
                         for y, w in enumerate(rows[x])]
                last = apply(apply(first, rows), rows)
                ok = sum(w for y, w in enumerate(last) if parity_pair(y, 1) == late)
                # Independent error events on disjoint permutation paths.
                assert ok*4*10**8 == den**3*(10**2+8**2)*(10**6+8**6)
        assert len(union) == 32
        same(6-log2(len(W)), 2+log2(64/len(union)))
    same(sigmas[0], 0.)
    assert sigmas[1] > 0
    print("Copy and cycle, transition entries through delay 3:", count)
    print(f"Stationary arrow per site: {sigmas[0]:.9f}, {sigmas[1]:.9f}")
    print(f"Two uniform messages, eligibility 1/2, cost 3 bits, "
          f"joint success {ok/den**3:.9f} in both systems")


def approximate():
    # A rare copy branch perturbs a parity encoding on a three-site ball.
    # Enumerate ideal/post-noise projections for every one/two-site panel.
    states = range(8)
    tests = bounds = 0
    for b, a in product((4, 10), (32, 256, 4096)):
        noise = bsc(3, 1, b)
        den = 4*a
        # Mix a balanced, nonlinear majority map with probability 1-1/a
        # and a deterministic input copy with probability 1/a.
        K = [[(a-1)*int((z.bit_count() & 1) == (x.bit_count() >= 2))
              + 4*(x == z) for z in states] for x in states]
        P = [apply(row, [[noise[z ^ y] for y in states] for z in states]) for row in K]
        assert apply([1]*8, K) == [den]*8
        for k in (1, 2):
            for panel in combinations(range(3), k):
                mask = sum(1 << i for i in panel)
                patterns = [v for v in states if v & mask == v]
                xi = 0.
                for kr, pr in zip(K, P):
                    z = [sum(w for x, w in enumerate(kr) if x & mask == v)
                         for v in patterns]
                    y = [sum(w for x, w in enumerate(pr) if x & mask == v)
                         for v in patterns]
                    # Residual noises on unobserved coordinates sum out.
                    inv = [[(b-1)**(k-(v ^ w).bit_count()) *
                            (-1)**(v ^ w).bit_count() for w in patterns] for v in patterns]
                    assert apply(y, inv) == [w*b**3*(b-2)**k for w in z]
                    err = max(abs(2**k*w-den) for w in z)
                    noisy = max(abs(2**k*w-den*b**3) for w in y)
                    assert err*b**3*(b-2)**k <= noisy*b**k
                    xi = max(xi, err/den)
                    tests += 1
                for j in range(1, 256):
                    prior = [(j >> i) & 1 for i in states]
                    out = apply(prior, P)
                    bound = F(3-k, 1/b, 1, 3-ent(prior))+log2(1+xi)
                    assert 3-ent(out) <= bound+1e-12
                    bounds += 1
    print("Approximate panels, integer inversions:", tests,
          "and entropy comparisons:", bounds)


def packing():
    # For exchangeable siblings it suffices to check uniform increments
    # on each weight sphere. Count all pairs by direct XOR.
    tests = 0
    for n in range(1, 9):
        words = range(1 << n)
        spheres = [[x for x in words if x.bit_count() == l] for l in range(n+1)]
        for sphere, increments in product(spheres, repeat=2):
            hist = None
            for z in sphere:
                ds = [0]*(n+1)
                for d in increments:
                    ds[(d ^ z).bit_count()] += 1
                if hist is None:
                    hist = ds
                assert hist == ds
                for a in range(n+1):
                    good = sum(ds[:a+1])
                    volume = sum(comb(n, b) for b in range(a+1))
                    assert good*len(sphere) <= volume*len(increments)
                    tests += 1
    print("Sibling sphere and ball comparisons:", tests)


def refreshed_blocks():
    """Enumerate two noisy repetition words with a common random label mask."""
    from fractions import Fraction as Q
    from math import lcm

    alphabet, pairs = range(8), range(64)
    maj = [int(x.bit_count() >= 2) for x in alphabet]
    par = [maj[x & 7] ^ maj[x >> 3] for x in pairs]
    tex = Path(__file__).with_name("bridge.tex").read_text(encoding="utf-8")
    graph = tex.split(r"\label{comparison}")[1].split(r"\end{tikzpicture}")[0]
    points = re.findall(r"\((\d+),(\.\d{9})\)", graph)
    assert len(points) == 22
    tests = traces = 0

    for a, b in ((1, 20), (1, 10), (1, 4), (2, 5)):
        p = Q(a, b)
        k0 = bsc(3, a, b)
        k1 = list(reversed(k0))
        mu = [k0[x] + k1[x] for x in alphabet]
        scale = sum(mu)
        assert scale == 2*b**3
        assert sum(mu[x] for x in alphabet if x & 1) == scale//2
        assert Q(sum(mu[x] for x in alphabet if x % 4 in (0, 3)), scale) == (
            1-2*p*(1-p))
        assert len(set(mu)) > 1
        pi = [mu[x & 7]*mu[x >> 3] for x in pairs]
        assert sum(pi) == scale**2
        delta = Q(sum(k0[x] for x in alphabet if maj[x]), b**3)
        assert delta == 3*p*p-2*p**3
        z = sum(Q(x*y, t*b**3) for x, y, t in zip(k0, k1, mu))
        assert delta <= z <= 2*delta
        sigmas = []

        for posterior in (True, False):
            denom = lcm(*mu) if posterior else 1
            r = [k1[x]*denom//mu[x] for x in alphabet] if posterior else maj
            if posterior:
                assert all(r[x]*mu[x] == k1[x]*denom for x in alphabet)
            # Single-block update before symmetrizing the two possible masks.
            mat = [[(denom-r[x])*k0[y] + r[x]*k1[y] for y in alphabet]
                   for x in alphabet]
            den = 2*(denom*b**3)**2

            def weight(x, y):
                def pair(t):
                    return mat[x & 7][t & 7]*mat[x >> 3][t >> 3]
                return pair(y) + pair(63 ^ y)

            rows = [[weight(x, y) for y in pairs] for x in pairs]
            assert apply(pi, rows) == [v*den for v in pi]
            for x, row in enumerate(rows):
                assert sum(row) == den
                for y in alphabet:
                    assert sum(row[y::8])*scale == mu[y]*den
                    assert sum(row[8*y:8*y+8])*scale == mu[y]*den
                for y in pairs:
                    if posterior:
                        assert pi[x]*row[y] == pi[y]*rows[y][x]
                    tests += 1
            # In a three-cycle a block pair and its reverse parent are
            # independent, so the second expectation uses the product law.
            forward = fsum(pi[x]/scale**2 * rows[x][y]/den *
                           log2(rows[x][y]/den) for x in pairs for y in pairs)
            backward = fsum(pi[x]/scale**2 * rows[x][y]/den *
                            log2(rows[y][x]/den) for x in pairs for y in pairs)
            independent = fsum(pi[x]*pi[y]/scale**4 * log2(rows[x][y]/den)
                               for x in pairs for y in pairs)
            copy, cycle = (forward-backward)/6, (forward-independent)/6
            logodds = log2((b-a)/a)
            top = (.5-float(p))*logodds
            assert -1e-12 <= copy <= top + 1e-12
            assert 0 < cycle <= top + 1e-12
            if posterior:
                same(copy, 0)
            else:
                assert copy <= 1/6+2*float(delta)*logodds
                assert cycle >= top-1/6-logodds*sqrt(log(2))/2
            sigmas.append(copy)
            if not posterior:
                sigmas.append(cycle)

            for baseline in ([pi] if posterior else [pi, [1]*64]):
                for msg in (0, 1):
                    v = [count if par[x] == msg else 0
                         for x, count in enumerate(baseline)]
                    assert 2*sum(v) == sum(baseline)
                    for y in alphabet:
                        assert 2*sum(v[y::8]) == sum(baseline[y::8])
                        assert 2*sum(v[8*y:8*y+8]) == sum(baseline[8*y:8*y+8])
                    if posterior:
                        # The matched stationary reset forgets the parity completely.
                        reset = apply(v, [pi]*64)
                        assert reset == [sum(v)*mass for mass in pi]
                        assert 2*sum(reset[y] for y in pairs if par[y] == msg) == sum(reset)
                    for t in range(1, 11):
                        v = apply(v, rows)
                        err = Q(sum(v[y] for y in pairs if par[y] != msg), sum(v))
                        bias = ((1-2*delta)**2 * (1-2*z)**(t-1)
                                if posterior else (1-2*delta)**t)
                        assert err == (1-bias**2)/2
                        if posterior:
                            assert err < Q(1, 2)
                        traces += 1
                        if p == Q(1, 10) and posterior and not msg:
                            ceiling = 1-h(flip(.1, t))
                            rep = (1-h(float((1-bias)/2)))/3
                            for j, rate in ((t+1, ceiling), (t+11, rep)):
                                assert int(points[j][0]) == t
                                same(float(points[j][1]), rate, 5.01e-10)
                            if t == 10:
                                assert rep > 3*ceiling
                                print(f"Ten steps, uniform {ceiling:.9f}, "
                                      f"reversible repetition {rep:.9f}, "
                                      f"unrestricted stationary law {1-h(.1):.9f}")
            if p == Q(1, 10):
                for i, t in enumerate((1, 10)):
                    assert int(points[i][0]) == t
                    same(float(points[i][1]), 1-h(.1), 5.01e-10)
        if p == Q(1, 10):
            print("Refreshed arrows, posterior copy, hard copy, hard cycle:",
                  " ".join(f"{v:.9f}" for v in sigmas))
    print("Repetition blocks: transition entries", tests,
          "and exact parity-error comparisons", traces)
    print("Delay figure: two endpoints and 20 discrete rates verified")


def label_bundles():
    """Six two-bit labels, a common mask, one arbitrary corrupt block."""
    q, blocks = 2, 6
    size = 1 << (q*blocks)
    alphabet = range(1 << q)
    masks = [sum(x << (q*i) for i in range(blocks)) for x in alphabet]
    single = {x << (q*i) for x in alphabet for i in range(blocks)}
    double = {x ^ y for x in single for y in single}
    volume = sum(comb(blocks, j)*3**j for j in range(3))
    assert len(double) == volume
    covered = set()
    centers = []
    for c in range(size):
        if c in covered:
            continue
        centers.append(c)
        covered.update(c ^ w ^ e for w in masks for e in double)
    assert len(centers)*len(masks)*volume >= size
    bits = (size//(len(masks)*volume)).bit_length()-1
    assert bits >= 2
    selected = centers[:1 << bits]
    decoded = {}
    for c, w, e in product(selected, masks, sorted(single)):
        y = c ^ w ^ e
        assert y not in decoded
        decoded[y] = c
    eligible = len(selected)*len(masks)
    for m in range(bits+1):
        for a in range(1 << m):
            group = [c ^ w for c in selected[a::1 << m] for w in masks]
            assert len(group) << m == eligible
            assert log2(size/len(group)) == m+log2(size/eligible)
            for i, x in product(range(blocks), alphabet):
                assert 4*sum((v >> (q*i)) & 3 == x for v in group) == len(group)
    print("Coset packing: centers", len(centers), "selected", len(selected),
          "decoded words", len(decoded), "bundle sizes", bits+1)


def continuous_time():
    """Finite comparisons to Tanabe's equation (8) and the two local tests."""
    from math import cos, exp, pi, sin

    def advance(rates, f, t):
        # Uniformization applied to an observable. All examples have rate*t <= 25.
        speed = max(sum(row.values()) for row in rates)
        assert speed*t <= 25
        w = exp(-speed*t)
        out = [w*z for z in f]
        mass = w
        for j in range(1, 120):
            f = [z+fsum(c*(f[y]-z) for y, c in row.items())/speed
                 for row, z in zip(rates, f)]
            w *= speed*t/j
            mass += w
            out = [v+w*z for v, z in zip(out, f)]
        same(mass, 1)
        return out

    detailed = costs = checks = 0
    for length, words in [(1, [0]), (3, [0, 7]), (4, [0, 3, 12, 15]),
                          (5, [0, 7, 28, 27])]:
        assert {v ^ w for v in words for w in words} == set(words)
        space = range(1 << length)
        # One minimum-weight error per syndrome, tie broken by the error value.
        leader = [min((x ^ w for w in words), key=lambda e: (e.bit_count(), e))
                  for x in space]
        label = [x ^ leader[x] for x in space]
        dist = [e.bit_count() for e in leader]
        for noise, kappa, beta in [(1, 4, 1), (2, 3, 1), (1, 3, 2)]:
            hi, lo = noise+kappa, noise+beta
            masses = [lo**d * hi**(length-d) for d in dist]
            total = sum(masses)
            rates = []
            for x in space:
                neighbors = [x ^ (1 << i) for i in range(length)]
                rates.append({y: hi if dist[y] < dist[x] else lo for y in neighbors})
            for x, row in enumerate(rates):
                for y, rate in row.items():
                    assert masses[x]*rate == masses[y]*rates[y][x]
                    detailed += 1
            mixed = [0]*len(space)
            for w in words:
                cond = [len(words)*masses[x] if label[x] == w else 0 for x in space]
                assert sum(cond) == total
                assert {cond[x]//masses[x] for x in space if cond[x]} == {len(words)}
                mixed = [v+c for v, c in zip(mixed, cond)]
                costs += 1
            assert mixed == [v*len(words) for v in masses]
            for i in range(length):
                bit = 1 << i
                u = sum(masses[x] for x in space if x & bit)/total
                a, b = [sum(masses[x]*rates[x][x ^ bit] for x in space
                            if bool(x & bit) == value)/total/prob
                        for value, prob in [(False, 1-u), (True, u)]]
                same(u, a/(a+b))
                f = [int(bool(x & bit))-u for x in space]
                for t in (.05, .25, 1.):
                    pft = advance(rates, f, t)
                    cov = fsum(w*z*y for w, z, y in zip(masses, f, pft))/total
                    bound = a*b/(a+b)**2*exp(-(a+b)*t)
                    weak = noise*hi/(noise+hi)**2*exp(-2*hi*t)
                    assert cov+1e-13 >= bound and bound+1e-13 >= weak
                    if length == 1:
                        same(cov, bound)
                    checks += 1
    print("Continuous time: balanced directed edges", detailed,
          "conditioned basins", costs, "one-site bounds", checks)

    # Clockwise and counterclockwise jumps in the order 00, 01, 11, 10.
    cycle = [{(x+1) % 4: 3, (x-1) % 4: 1} for x in range(4)]
    g = [[int(bool(x & bit))-.5 for x in (0, 1, 3, 2)] for bit in (1, 2)]
    for t in (.125, .5, pi/4, 1., 2.):
        for i in range(2):
            pt = advance(cycle, g[i], t)
            auto, cross = [fsum(a*b for a, b in zip(v, pt))/4
                           for v in (g[i], g[1-i])]
            same(auto, exp(-4*t)*cos(2*t)/4)
            same(abs(cross), exp(-4*t)*abs(sin(2*t))/4)
            if t == pi/4:
                same(auto, 0)
                same(abs(cross), exp(-pi)/4)
    print(f"Directed square at pi/4: zero autocovariance, "
          f"absolute cross covariance {exp(-pi)/4:.9f}")

    # Exact head sum and tail from the negative binomial generating function.
    from fractions import Fraction as Q
    count = 0
    for J in range(1, 31):
        for j in range(J+1):
            partial = sum(Q(comb(j+l, l), 4**l) for l in range(3*J+2-j))
            tail = Q(4, 3)**(j+1)-partial
            assert 0 < tail <= Q(1, 2**(J+1))
            assert partial <= 2**(J+1)
            assert (Q(1, 2**J)-tail)/partial >= Q(1, 2**(3*J+1))
            count += 1
    print("Backward Taylor coefficient and tail checks:", count)


if __name__ == "__main__":
    curves()
    figure()
    local()
    dynamics()
    approximate()
    packing()
    refreshed_blocks()
    label_bundles()
    continuous_time()
    print("All finite checks passed.")
