"""Exact four-site counterexample with pooled binary difference reports.

Every site retains its bit or independently redraws a fair bit.  A frame gives
only the number of unlike pairs on K4.  The hidden-state replay and the Walsh
basis calculation below use independent representations.  Standard library.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm, prod


V = 15
STATES = range(16)
EVEN = tuple(s for s in STATES if s.bit_count() % 2 == 0)
PAIRS = tuple(s for s in EVEN if s.bit_count() == 2)
SIZES = (0, 3, 4)
EMIT = {k: tuple(s for s in STATES if s.bit_count()*(4-s.bit_count()) == k)
        for k in SIZES}


def character(u, state):
    return (-1)**((u & state).bit_count())


def eigenvalue(rates, u):
    return prod(r for i, r in enumerate(rates) if (u >> i) & 1)


def dual(u):
    return u ^ V if u in PAIRS else u


def transition(rates):
    # P(bit stays) = (1 + retention)/2, including redraws of the same bit.
    flip = [prod((1 + (-1)**((mask >> i) & 1)*r)/2
                 for i, r in enumerate(rates)) for mask in STATES]
    assert sum(flip) == 1 and min(flip) > 0
    return [[flip[s ^ t] for t in STATES] for s in STATES]


def conjugacy(rates, other, left, right):
    assert set(map(dual, EVEN)) == set(EVEN)
    assert dual(0) == 0 and dual(V) == V
    for u in EVEN:
        assert dual(dual(u)) == u
        assert eigenvalue(rates, u) == eigenvalue(other, dual(u))
    # Derive the eigenvalues directly from the 16 by 16 transition kernels.
    for rho, matrix in ((rates, left), (other, right)):
        for u in EVEN:
            for s in STATES:
                assert sum(matrix[s][t]*character(u, t) for t in STATES) == (
                    eigenvalue(rho, u)*character(u, s))
    # Multiplication by the sign sum H connects masks at distance two.
    # Also check every observed-count projector directly in the Walsh basis.
    for u in EVEN:
        for w in EVEN:
            adj = (u ^ w).bit_count() == 2
            assert adj == ((dual(u) ^ dual(w)).bit_count() == 2)
            total = 0
            for k, group in EMIT.items():
                entry = sum(character(u ^ w, s) for s in group)
                assert entry == sum(character(dual(u) ^ dual(w), s) for s in group)
                total += (6-2*k)*entry
            assert total == 16*adj
    print("Eight even Walsh modes, two kernels and three count projectors verified.")


def replay(left, right, steps=8):
    # Start with uniform mass. Integer rows have common denominator
    # 16 * scale**(length-1) for the two laws after each observed word.
    scale = lcm(*(x.denominator for m in (left, right) for r in m for x in r))
    def scaled(matrix):
        return [[int(scale*x) for x in row] for row in matrix]
    a, b = scaled(left), scaled(right)
    def advance(matrix, group, row):
        return [sum(matrix[s][t]*x for s, x in zip(group, row)) for t in STATES]
    totals = [0]*steps
    def check(i, left_mass, right_mass):
        for group in EMIT.values():
            l = [left_mass[s] for s in group]
            r = [right_mass[s] for s in group]
            assert sum(l) == sum(r) > 0
            totals[i] += 1
            if i+1 < steps:
                check(i+1, advance(a, group, l), advance(b, group, r))
    check(0, [1]*16, [1]*16)
    assert totals == [3**i for i in range(1, steps+1)]
    print(f"All {sum(totals):,} pooled count words through length {steps} agree.")


if __name__ == "__main__":
    # Each denominator has a private prime, proving multiplicative independence.
    roots = (F(4, 5), F(6, 7), F(8, 11), F(9, 13))
    assert tuple(x.denominator for x in roots) == (5, 7, 11, 13)
    for x in roots:
        assert all(y.numerator % x.denominator for y in roots)
    rates = tuple(x*x for x in roots)
    other = tuple(prod(roots)/r for r in rates)
    assert all(0 < r < 1 for r in rates+other)
    assert len(set(rates+other)) == 8
    assert len(set(eigenvalue(rates, u) for u in EVEN)) == 8
    assert prod(rates) == prod(other) == prod(roots)**2
    print("First retentions:", *rates)
    print("Dual retentions: ", *other)
    print("The two sets of site retentions are disjoint.")
    # With labelled reports, lag-one sign correlations recover the endpoint
    # products. No permutation of the four sites identifies these assignments.
    pairs = tuple(combinations(range(4), 2))
    assert all(any(rates[i]*rates[j] != p[i]*p[j] for i, j in pairs)
               for p in permutations(other))
    print("All 24 site matchings fail for labelled lag-one correlations.")
    first, second = transition(rates), transition(other)
    conjugacy(rates, other, first, second)
    replay(first, second)
