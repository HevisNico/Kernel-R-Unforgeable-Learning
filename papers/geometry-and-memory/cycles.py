"""Exact cycle moments, hidden-state splitting and a degree-three separator."""
from fractions import Fraction as F
from itertools import product, permutations
from functools import reduce
from math import prod


def transpose(a):
    return tuple(zip(*a))


def eye(n):
    return tuple(tuple(F(i == j) for j in range(n)) for i in range(n))


def mat(a, b):
    cols = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols) for row in a)


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def mix(weighted):
    return tuple(tuple(sum(p*x for (p, _), x in zip(weighted, col))
                       for col in zip(*rows))
                 for rows in zip(*(a for p, a in weighted)))


def adj(p, pi):
    return tuple(tuple(pi[j]*p[j][i]/pi[i] for j in range(len(pi)))
                 for i in range(len(pi)))


def nonzero_polynomial(moment):
    # Newton's elementary sums. This interface is not given a matrix size.
    e, s = [F(1)], [F(0)]
    while True:
        j = len(e)
        s.append(moment(j))
        ej = sum((-1)**(i-1)*e[j-i]*s[i] for i in range(1, j+1))/j
        if not ej:
            return [(-1)**i*v for i, v in enumerate(e)]
        assert ej > 0
        e.append(ej)


def remove_ones(coeff):
    k = 0
    while sum(coeff) == 0:
        k += 1
        coeff = [sum(coeff[:j]) for j in range(1, len(coeff))]
    return k, coeff


def multiplicity_query(cycle, mu, length):
    # Evaluate the signed traces by expanding each doubled path. The oracle
    # supplies normalized cycle probabilities for this report pattern.
    words = list(product(range(len(mu)), repeat=length))
    weights = {w: prod(mu[i] for i in w) for w in words}

    def moment(j):
        return sum(prod(weights[w] for w in ws)*cycle(ws) for ws in product(words, repeat=j))

    return remove_ones(nonzero_polynomial(moment))


def identify(cycle, mu):
    last = None
    for length in range(2, 20):  # Safety guard for these small tests only.
        r, coeff = multiplicity_query(cycle, mu, length)
        if r == last:
            return r, length, coeff
        last = r
    raise AssertionError("moment rule did not stop")


def check_model(pi, mu, ps, expected, literal=False):
    n = len(pi)
    ident = eye(n)
    assert sum(pi) == sum(mu) == 1
    assert mix(list(zip(mu, ps))) == (pi,)*n
    for p in ps:
        assert all(sum(row) == 1 for row in p+adj(p, pi))
    # Here each word can be contracted independently, with no truncation.
    from functools import lru_cache

    @lru_cache(None)
    def double(w):
        p = reduce(mat, [ps[i] for i in w])
        return mat(adj(p, pi), p)

    def cycle(ws):
        return trace(reduce(mat, [double(w) for w in ws]))

    if literal:
        # Independently sum out the hidden states of an oriented 4-cycle.
        for i, j in product(range(len(mu)), repeat=2):
            def likelihood(a, b, y):
                return mu[y]*ps[y][a][b]/pi[b]
            mass = sum(pi[a]*pi[b]*pi[c]*pi[d]*likelihood(b, a, j)*likelihood(c, b, i)
                       * likelihood(c, d, i)*likelihood(d, a, j)
                       for a, b, c, d in product(range(n), repeat=4))
            assert mass == cycle(((i, j),))*(mu[i]*mu[j])**2

    r, length, coeff = identify(cycle, mu)
    assert r == expected
    # If det(sI-B) with zeros and ones removed is h, use s*h(s)/h(1).
    b = mix([(prod(mu[i] for i in w), double(w))
             for w in product(range(len(mu)), repeat=length)])
    poly = ident
    for c in coeff[1:]:
        poly = mix([(1, mat(poly, b)), (c, ident)])
    proj = mix([(1/sum(coeff), mat(b, poly))])
    assert trace(proj) == r and mat(proj, proj) == proj
    assert adj(proj, pi) == proj
    assert all(mat(proj, p) == mat(p, proj) for p in ps)
    assert all(v in (0, r*pi[j]) for row in proj for j, v in enumerate(row))
    print(f"q={n}, r={r}, stopped at L={length}, nonzero residual degree={len(coeff)-1}")
    return cycle, proj


def examples():
    binary = (F(1, 2),)*2
    exact = (eye(2), eye(2)[::-1])
    clean, _ = check_model(binary, binary, exact, 2, True)
    pi = F(1, 2), F(1, 3), F(1, 6)
    split = tuple(tuple(tuple(2*p if ((i > 0) ^ (j > 0)) == d else 0
                              for j, p in enumerate(pi)) for i in range(3)) for d in (0, 1))
    hidden, _ = check_model(pi, binary, split, 2, True)
    words = list(product(range(2), repeat=2))
    patterns = [ws for k in (1, 2, 3) for ws in product(words, repeat=k)]
    assert all(clean(ws) == hidden(ws) for ws in patterns)
    print(f"{len(patterns)} matching doubled-word patterns after a nonuniform hidden split.")
    # A biased binary stationary kernel, with a different reverse law in the
    # next three-state example. Both have a strictly contracting component.
    pi2 = (F(2, 3), F(1, 3))
    pos = ((F(3, 4), F(1, 4)), (F(1, 2), F(1, 2)))
    neg = mix([(2, (pi2,)*2), (-1, pos)])
    check_model(pi2, binary, (pos, neg), 1, True)
    direction = ((0, 1, -1), (-1, 0, 1), (1, -1, 0))
    directed = tuple(tuple(tuple(mass + s*direction[i][j]/(36*pi[i])
                                 for j, mass in enumerate(pi))
                           for i in range(3)) for s in (-1, 1))
    assert adj(directed[0], pi) == directed[1] != directed[0]
    check_model(pi, binary, directed, 1, True)


def fano():
    # A binary linear map is given by the three images of basis vectors.
    def apply(g, x):
        return (g[0] if x & 1 else 0) ^ (g[1] if x & 2 else 0) ^ (g[2] if x & 4 else 0)

    def dual_fixed(g, y):
        return all(((image & y).bit_count() - ((1 << j) & y).bit_count()) % 2 == 0
                   for j, image in enumerate(g))

    states = set(range(1, 8))
    group = [g for g in permutations(states, 3) if {apply(g, x) for x in states} == states]
    assert len(group) == 168
    points = {g: {x for x in states if apply(g, x) == x} for g in group}
    lines = {g: {x for x in states if dual_fixed(g, x)} for g in group}
    assert all(len(points[g]) == len(lines[g]) for g in group)
    a, b = (1, 3, 4), (1, 2, 5)
    counts = [len(f[a] & f[b]) for f in (points, lines)]
    assert counts == [1, 3]
    assert [F(k, 7**6 * 24**7)*168**7 for k in counts] == [7, 21]
    print("GL(3,2): all 168 fixed-point counts agree, joint counts 1 and 3.")
    print("Bridge pattern divided by product marginals: 7 and 21.")


def delayed_drop():
    # A report transports two shifted bits of three. It takes three steps to
    # erase all dependence. Contract the sum over words by a matrix recurrence.
    n = 8
    pi = (F(1, n),)*n
    ps = [tuple(tuple(F(int((z >> 1) == ((x & 3) ^ y)), 2)
                      for z in range(n)) for x in range(n)) for y in range(4)]
    assert mix([(F(1, 4), p) for p in ps]) == (pi,)*n
    b = eye(n)
    dims = []
    for _ in range(4):
        b = mix([(F(1, 4), mat(mat(transpose(p), b), p)) for p in ps])
        def moment(j):
            return trace(reduce(mat, [b]*j))
        dims.append(remove_ones(nonzero_polynomial(moment))[0])
    assert dims == [4, 2, 1, 1]
    print("Three-bit shift. Preserved dimensions:", *dims)


def check_validation():
    # On a path, test the two uses of a symmetric walk in the unknown-channel
    # reader. Enumerate every validation mask for fixed candidate scores.
    n = 8
    q = tuple(tuple(F(1, 4) if abs(i-j) == 1 else
                    F(3 if i in (0, n-1) else 2, 4) if i == j else F(0)
                    for j in range(n)) for i in range(n))
    q = reduce(mat, [q]*6)
    assert q == transpose(q) and all(sum(row) == 1 for row in q)
    rewards = [(1, 1, 1, 1, 0, 0, 0, 0), (0, 0, 0, 0, 1, 1, 1, 1), (1, 0)*4]
    means = [[sum(p*v for p, v in zip(row, f)) for f in rewards] for row in q]
    alpha = F(1, 2)
    worst = F(0)
    for mask in product((0, 1), repeat=n):
        est = [[sum(p*v*m for p, v, m in zip(row, f, mask))/alpha
                for f in rewards] for row in q]
        chosen = [max(range(len(rewards)), key=row.__getitem__) for row in est]
        by_centre = sum(row[h] for row, h in zip(means, chosen))
        by_site = sum(sum(p*rewards[h][i] for p, h in zip(row, chosen))
                      for i, row in enumerate(q))
        assert by_centre == by_site
        for a, truth, h in zip(est, means, chosen):
            regret = max(truth)-truth[h]
            assert regret <= 2*max(abs(v-w) for v, w in zip(a, truth))
            worst = max(worst, regret)
    assert worst > 0
    print("256 validation masks. Risk exchange and pointwise regret bounds passed.")


def decision_test():
    # A two-bit state. One difference always survives, the other is erased
    # with probability 1/2. The payoff can depend on both coordinates.
    from math import log2
    uniform = (F(1, 4),)*4
    rewards = ((4, 1, 2, 0), (0, 3, 1, 4), (1, 1, 4, 1))

    def bayes(p):
        return max(sum(v*s for v, s in zip(p, action)) for action in rewards)/4

    prior = bayes(uniform)
    block = sum(bayes(tuple(F((x >> 1) == c, 2) for x in range(4))) for c in range(2))/2
    full = sum(map(bayes, eye(4)))/4
    assert prior < block < full
    letters = []
    for high, low in product(range(2), (0, 1, None)):
        prob = F(1, 4) if low is None else F(1, 8)
        kernel = tuple(tuple(F(int(((x ^ z) >> 1) == high and
                                   (low is None or ((x ^ z) & 1) == low)),
                               2 if low is None else 1)
                             for z in range(4)) for x in range(4))
        letters.append((prob, kernel))
    assert mix(letters) == (uniform,)*4
    posterior = {row: F(1, 4) for row in eye(4)}
    for j in range(1, 25):
        new = {}
        for p, mass in posterior.items():
            for prob, kernel in letters:
                q = mat((p,), kernel)[0]
                new[q] = new.get(q, 0) + prob*mass
        posterior = new
        assert sum(new.values()) == 1
        value = sum(mass*bayes(p) for p, mass in new.items())
        bits = sum(float(mass*v)*log2(4*v) for p, mass in new.items() for v in p if v)
        assert value == block + (full - block)/2**j
        assert abs(bits-(1+2**-j)) < 1e-12
    print(f"Two-bit path, 24 depths. Payoff levels {prior}, {block}, {full}.")
    print("Mean logarithmic gain at depth j equals 1 + 2^(-j) bits.")


if __name__ == "__main__":
    examples()
    delayed_drop()
    fano()
    check_validation()
    decision_test()
    print("Exact rank, projection, cycle and degree checks passed.")
