"""Finite checks for choice-bounds.md. Standard library plus optional SciPy."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import floor


def words():
    """r=sqrt(2)*radius*spin/speed. For r=2 use eight directions.
    The signs of 1-r*cos(theta) are negative at offsets 0,+/- pi/4.
    """
    yield (1, 1, 1, 1)
    for k in range(8):
        yield tuple(-1 if (k-2*j) % 8 in (0, 1, 7) else 1 for j in range(4))


def physical():
    motions = list(words())
    assert len(set(motions)) == 9
    noise = list(product((-1, 1), repeat=4))
    table = {s: [tuple(i*j for i, j in zip(s, x)) for x in noise] for s in motions}
    assert all(Counter(row) == Counter(noise) for row in table.values())
    comparisons = 0
    for s, t in combinations(motions, 2):
        for a, b in zip(table[s], table[t]):
            assert a != b
            comparisons += 1
    print(f"9 motions, 16 shared arrivals, {comparisons} paired changes")
    print("All 9 separate action laws are identical")


def profiles(k, largest):
    if k == 0:
        yield ()
    for n in range(1, min(k, largest)+1):
        for rest in profiles(k-n, n):
            yield (n,)+rest


def lower(m, p, q):
    theta = (p-q)*m/(m-1)
    if theta == 1:
        return Q(0)
    mu = m*(p-theta)/(1-theta)
    j = floor(mu)
    return (1-theta)*(j*(j-1)+2*j*(mu-j))/(m*(m-1))


def sharpness():
    cases = inequalities = 0
    for m in range(2, 10):
        for k in range(m+1):
            for sizes in profiles(k, k):
                d = len(sizes)
                c = k*k-sum(n*n for n in sizes)
                assert Q(c, m*(m-1)) >= lower(m, Q(k, m), Q(d, m))
                for j in range(m):
                    assert (m-1)*c >= 2*j*(m*d-k)-j*(j+1)*(m-1-k+d)
                    inequalities += 1
                cases += 1
        # The symmetric construction. Check both endpoints and mixtures.
        for theta, h in product((Q(i, 4) for i in range(5)), range(4*m+1)):
            mu = Q(h, 4)
            j = floor(mu)
            mix = mu-j
            p = theta+(1-theta)*mu/m
            q = theta/m+(1-theta)*mu/m
            actual = (1-theta)*((1-mix)*j*(j-1)+mix*j*(j+1))/(m*(m-1))
            assert lower(m, p, q) == actual
    assert lower(9, Q(9, 10), Q(9, 10)) == Q(4, 5)
    assert lower(9, Q(1), Q(1)) == 1
    print(f"Recovery bound: {cases} class profiles, {inequalities} integer inequalities")
    print("At m=9 and p=q=9/10, the sharp lower bound is 4/5")


def marginals():
    """Compare the two sharp bounds with the full joint-law program."""
    from scipy.optimize import linprog

    def optimum(cost, *, eq=None, beq=None, rows=None, limits=None):
        result = linprog(cost, A_eq=eq, b_eq=beq, A_ub=rows, b_ub=limits,
                         method="highs", bounds=(0, None))
        assert result.success, result.message
        return result.fun

    def check(p):
        m, n = len(p), len(p[0])
        possible = list(product(range(n+1), repeat=m))  # n means abstain
        bad = [int(len(set(a)-{n}) >= 2) for a in possible]
        eq = [[1]*len(possible)]
        beq = [1]
        for i in range(m):
            for y in range(n):
                eq.append([int(a[i] == y) for a in possible])
                beq.append(p[i][y])
        lo = optimum(bad, eq=eq, beq=beq)
        hi = -optimum([-b for b in bad], eq=eq, beq=beq)
        # Variables are b,c_1,...,c_n. Use all subset inequalities
        # instead of positive-part auxiliaries in the small examples.
        rows = [[1]*(n+1)]
        limits = [1]
        for mask in product((0, 1), repeat=n):
            rows.append([-1]+[-x for x in mask])
            limits.append(-max(sum(x*y for x, y in zip(row, mask)) for row in p))
        lower_b = optimum([1]+[0]*n, rows=rows, limits=limits)
        total = sum(map(sum, p))
        upper_b = min(1, total/2, total-max(map(sum, p)), total-max(map(sum, zip(*p))))
        assert abs(lo-lower_b) < 1e-8 and abs(hi-upper_b) < 1e-8
        common = sum(map(max, zip(*p))) <= 1+1e-10
        assert common == (lo < 1e-8)

    cases = 0
    for m, n in ((3, 2), (2, 3)):
        rows = [tuple(x/2 for x in row) for row in product(range(3), repeat=n)
                if sum(row) <= 2]
        for p in product(rows, repeat=m):
            check(p)
            cases += 1
    print(f"Refusal and control: {cases} marginal tables checked by joint optimization")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--lp", action="store_true", help="add joint-law checks using SciPy")
    args = ap.parse_args()
    physical()
    sharpness()
    if args.lp:
        marginals()
