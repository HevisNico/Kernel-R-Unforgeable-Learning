"""Finite checks for the observable triangle bound and its sharp exponents.

Only Python's standard library is needed. Counts, probabilities and variation
distances use exact rational arithmetic. Information is in bits, evaluated
with 85-digit Decimal arithmetic. The path calculation uses integer masses.
"""
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

getcontext().prec = 85
LN2 = D(2).ln()
TOL = D('1e-68')
SIGNS = (-1, 1)


def dec(v):
    return D(v.numerator) / D(v.denominator)


@lru_cache(maxsize=None)
def log2(v):
    return dec(v).ln() / LN2


def marginal(joint, indices):
    ans = Counter()
    for word, mass in joint.items():
        ans[tuple(word[k] for k in indices)] += mass
    return ans


def entropy(joint, indices):
    return -sum(dec(p)*log2(p) for p in marginal(joint, indices).values() if p)


def mi(joint, first, second):
    return entropy(joint, first) + entropy(joint, second) - entropy(joint, first+second)


def tv(p, q):
    return sum(abs(p.get(i, 0) - q.get(i, 0)) for i in p.keys() | q.keys()) / 2


def bayes_error(joint, target, information):
    maxima = {}
    for key, mass in marginal(joint, information+(target,)).items():
        maxima[key[:-1]] = max(maxima.get(key[:-1], 0), mass)
    return 1 - sum(maxima.values())


def enumerate_triangle(channel):
    """Joint distribution of (X1,X2,X3,A,B,C), including report refinements."""
    joint = Counter()
    for x, y, z in product(SIGNS, repeat=3):
        for (a, pa), (b, pb), (c, pc) in product(
                channel[x, y].items(), channel[y, z].items(), channel[x, z].items()):
            if pa*pb*pc:
                joint[x, y, z, a, b, c] += pa*pb*pc/8
    assert sum(joint.values()) == 1
    return joint


def check_bounds(joint, channel):
    """Check the intermediate estimates with q=2 and minimum prior 1/2."""
    alpha = max(mi(joint, (3,), (5,)), mi(joint, (4,), (5,)))
    info = mi(joint, (5,), (3, 4))
    deficit = max(D(0), 1-info)
    u = (4*max(D(0), alpha)/LN2).sqrt()
    delta = deficit + u
    h = (LN2*delta/2).sqrt()
    e = LN2*delta
    for v in (0, 2):
        assert mi(joint, (v,), (5,)) <= u+TOL
    assert mi(joint, (0,), (3, 4)) <= 2*u+TOL
    given_source = entropy(joint, (0, 2, 5)) - entropy(joint, (0, 5))
    given_path = entropy(joint, (3, 4, 5)) - entropy(joint, (3, 4))
    given_states = entropy(joint, (0, 1, 2, 3, 4, 5)) - entropy(joint, (0, 1, 2, 3, 4))
    residual = given_path - given_states
    # In the uniform binary case log2(q) - H(X3) is zero.
    assert abs(1-info+mi(joint, (0,), (5,))-given_source-residual) < TOL
    assert given_source+residual <= delta+TOL
    assert dec(bayes_error(joint, 2, (0, 5))) <= e+TOL

    reports = marginal(joint, (3, 4, 5))
    reference = {(x,)+word: w/2 for word, w in reports.items() for x in SIGNS}
    assert dec(tv(marginal(joint, (0, 3, 4, 5)), reference)) <= D(3).sqrt()*h+TOL
    letters = {i for row in channel.values() for i in row}
    maps = {i: {x: max(SIGNS, key=lambda z: channel[x, z].get(i, 0))
                for x in SIGNS} for i in letters}
    disagreement = sum(w for (i, j, k), w in reports.items()
                       if any(maps[k][x] != maps[j][maps[i][x]] for x in SIGNS))
    r = 2*(3*e+D(3).sqrt()*h)*8
    assert dec(disagreement) <= r/8+TOL
    if r <= D(1)/16:
        # Use the conditional law of the MAP functions and recover their modes.
        classes = {i: tuple(maps[i][x] for x in SIGNS) for i in letters}
        mu = marginal(joint, (5,))
        modes = {}
        for (x, z), row in channel.items():
            law = Counter()
            for i, weight in row.items():
                law[classes[i]] += weight
            g = max(law, key=law.get)
            assert dec(1-law[g]) <= r+TOL and g[SIGNS.index(x)] == z
            modes[x, z] = g
            support = [i for i in letters if classes[i] == g]
            norm = sum(mu[i,] for i in support)
            reconstructed = {i: mu[i,]/norm for i in support}
            assert dec(tv(row, reconstructed)) <= 8*r+TOL
        assert len(set(modes.values())) == 2
        for x, y, z in product(SIGNS, repeat=3):
            assert modes[x, z] == tuple(modes[y, z][SIGNS.index(t)] for t in modes[x, y])
    return alpha, info, r


def leak(k):
    """Each edge emits parity and an independent weak reading of its tail."""
    rho = F(1, 2**k)
    rows = {(x, z): {(x*z, y): (1+x*y*rho)/2 for y in SIGNS}
            for x, z in product(SIGNS, repeat=2)}
    joint = enumerate_triangle(rows)
    alpha, info, r = check_bounds(joint, rows)
    # A binary exact group channel has identical rows at (+,+) and (-,-).
    # Half their distance is a lower bound attained by the fair refinement.
    lower = tv(rows[1, 1], rows[-1, -1])/2
    fair = {s: {(s, y): F(1, 2) for y in SIGNS} for s in SIGNS}
    upper = max(tv(row, fair[x*z]) for (x, z), row in rows.items())
    assert lower == upper == rho/2
    t = rho**2
    formula = sum(dec(1+s*t)*log2(1+s*t)/2 for s in SIGNS)
    for i, j in ((3, 4), (3, 5), (4, 5)):
        assert abs(mi(joint, (i,), (j,))-formula) < TOL
    assert 1-TOL <= info <= 1+3*dec(t*t)/LN2+TOL
    scaled = alpha/dec(t*t)
    assert 1/(2*LN2)-D('1e-50') <= scaled <= 1/(2*LN2*(1-dec(t*t)))+D('1e-50')
    print(f'1/{2**k:<5} {scaled:.10f}  {info-1:.5E}  {str(lower):>8}   {r <= D(1)/16}')


def path_error(edges, rho):
    """Transport all weak tail readings to the first vertex by exact parities.

    Relative to the true first state the transported signs are independent
    with success probability (1+rho)/2. Odd sample size excludes ties.
    """
    assert edges % 2 == 1
    p = (1+rho)/2
    a, d = p.numerator, p.denominator
    b = d-a
    term = b**edges
    total = term
    for j in range(edges//2):
        term, rest = divmod(term*(edges-j)*a, (j+1)*b)
        assert not rest
        total += term
    return F(total, d**edges)


def paths():
    rho = F(1, 8)
    print('Clean path, rho=1/8. Majority error at every site and Hoeffding bound')
    last = F(1, 2)
    for edges in (1, 31, 255, 1023, 4095):
        err = path_error(edges, rho)
        bound = (-dec(rho**2)*edges/2).exp()
        assert 0 < err < last and dec(err) <= bound
        assert edges != 1 or err == (1-rho)/2
        last = err
        print(f'{edges:4} edges   {dec(err):.8E}   {bound:.8E}')


def erasures():
    for k in (1, 3, 6, 12):
        p = F(1, 2**k)
        rows = {(x, z): {x*z: 1-p, 0: p} for x, z in product(SIGNS, repeat=2)}
        joint = enumerate_triangle(rows)
        alpha, info, _ = check_bounds(joint, rows)
        assert abs(alpha) < TOL and abs(info-dec((1-p)**3)) < TOL
        for v in range(3):
            assert bayes_error(joint, v, (3, 4, 5)) == F(1, 2)
        assert bayes_error(joint, 2, (0, 3, 4, 5)) == p*(2*p-p**2)/2
        # The erased letter must be absent from at least one difference class.
        # The pure parity channel attains this lower bound on maximum row TV.
        assert max(tv(row, {x*z: F(1)}) for (x, z), row in rows.items()) == p
    print('Four erasure rates: exact source-pinned error p*(2p-p^2)/2 and row TV p.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    print('rho     a/rho^4       I(C;AB)-1    row TV   r <= p_min/8')
    for exponent in (1, 2, 4, 6, 8, 10, 12, 16):
        leak(exponent)
    print(f'The quartic coefficient tends to 1/(2 ln 2) = {1/(2*LN2):.10f}.')
    paths()
    erasures()
    print('All checks passed.')
