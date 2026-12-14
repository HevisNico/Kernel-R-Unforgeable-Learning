"""Finite checks for stages.md and checkpoints.md. Python 3.10+, standard library.

Exact small examples exercise separate proof steps. The asymptotic
conclusions do not follow from these tests.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

TRITS = range(3)


def representation(y, g):
    return tuple((v - g[u]) % 3 for u, v in zip((0,) + y, y))


def parity(values):
    return sum(values) % 2


def degree():
    # The constant, singleton and pair indicators on three ternary
    # variables, omitting baseline value 2. They span all sums of
    # functions of two variables over F_2.
    words = list(product(TRITS, repeat=3))
    basis = []
    for arity in range(3):
        for positions in combinations(range(3), arity):
            for values in product(range(2), repeat=arity):
                basis.append(sum(1 << i for i, y in enumerate(words)
                                 if tuple(y[j] for j in positions) == values))
    assert len(basis) == 19
    value = 0
    histogram = Counter()
    for index in range(1, 1 << len(basis)):
        # Change one coefficient at a time in reflected Gray order.
        value ^= basis[(index & -index).bit_length() - 1]
        histogram[value.bit_count()] += 1
    assert min(histogram) == 3
    print("Nonzero sums of binary-valued functions of arity at most two",
          histogram.total(), "minimum weight", min(histogram))


def cylinders():
    # All local triangular bijections from one unary trit function,
    # every nonempty parity, every cylinder, every number of erasures.
    n, d = 4, 2
    words = list(product(TRITS, repeat=n))
    cases = constant = estimates = 0
    for g in product(TRITS, repeat=3):
        paths = {y: representation(y, g) for y in words}
        assert len(set(paths.values())) == 3**n
        supports = [{i-1, i} if i and len(set(g)) > 1 else {i} for i in range(n)]
        for mask in range(1, 1 << n):
            chosen = [i for i in range(n) if (mask >> i) & 1]
            size = len(chosen)
            sign = {y: (-1)**parity(x[i] for i in chosen) for y, x in paths.items()}
            assert sum(sign.values()) == 3**(n-size)
            for hidden in range(n+1):
                mass = 0
                for fixed in combinations(range(n), n-hidden):
                    touched = sum(not supports[i].isdisjoint(fixed) for i in chosen)
                    sums = Counter()
                    for y in words:
                        sums[tuple(y[i] for i in fixed)] += sign[y]
                    assert len(sums) == 3**len(fixed)
                    for raw in sums.values():
                        cases += 1
                        if abs(raw) == 3**hidden:
                            assert d*touched >= size
                            constant += 1
                        if d*touched < size:
                            # At least one surviving essential variable.
                            assert 9*abs(raw) <= 7*3**hidden
                        mass += abs(raw)
                mean = Fraction(mass, comb(n, hidden)*3**n)
                assert mean <= (1-Fraction(2*size, 3**d*d**4*n))**hidden
                estimates += 1
    print("Parity cylinders", cases, "constant", constant, "erasure estimates", estimates)


def tables():
    cases = 0
    for controls in product(TRITS, repeat=4):
        index = 2*parity(controls[:2]) + parity(controls[2:])
        for data in product(TRITS, repeat=4):
            answer, matches = 0, 0
            for candidate in range(4):
                match = True
                for i in range(2):
                    bit = parity(controls[2*i:2*i+2])
                    if bit != (candidate >> (1-i)) & 1:
                        match = False
                if match:
                    answer ^= data[candidate] % 2
                    matches += 1
            assert matches == 1 and answer == data[index] % 2
            cases += 1
    print("Sequential and directly indexed table cases", cases)


def cover():
    # Two tables of two trits and two controls. The second address
    # includes the prefix from the first row. Condition on observed
    # controls and the last address and try every predicted mask.
    n = 6
    support = [{0}] + [{i-1, i} for i in range(1, n)]
    groups = defaultdict(list)
    for y in product(TRITS, repeat=n):
        x = representation(y, (1, 0, 0))
        v = (x[0] % 2, (x[0]+x[1]) % 2)
        groups[y[0], v[1]].append(v)
    trials = 0
    for group in groups.values():
        for mask in range(1 << n):
            predicted = {i for i in range(n) if (mask >> i) & 1}
            hits = loss = 0
            for v in group:
                selected = (2+v[0], 4+v[1])
                read = set().union(*(support[i] for i in selected))
                hits += sum(not support[i].isdisjoint(predicted) for i in selected)
                loss += len(read ^ predicted)
            capacity = sum(not row.isdisjoint(predicted) for row in support[2:])
            assert capacity <= 2*len(predicted)
            twice_tv_mass = sum(abs(sum((-1)**v[i] for v in group)) for i in (0, 1))
            assert 2*hits <= capacity*len(group) + twice_tv_mass
            assert 2*len(group) - hits <= 2*loss
            trials += 1
    print("Conditional support coverage checks", trials)


def frequencies():
    # Prefix characters at every other row, with two-bit addresses.
    j, count, gap = 2, 3, 2
    histogram = Counter()
    for v in product(range(1 << j), repeat=count):
        coefficient = 0
        weight = 0
        for item in reversed(v):
            coefficient ^= item
            weight += coefficient.bit_count()
        histogram[weight] += 1
        direct = []
        for pos in range(j*count*gap):
            state = value = 0
            for row in range(count*gap):
                if row == pos//j:
                    state ^= 1 << (pos % j)
                if (row+1) % gap == 0:
                    value ^= (state & v[row//gap]).bit_count() % 2
            direct.append(value)
        assert sum(direct) == gap*weight
    assert all(histogram[t] == comb(j*count, t) for t in range(1+j*count))
    print("Suffix frequency weights", [histogram[i] for i in range(7)])


def posteriors():
    # Exact Parseval identity on nonlinear control coordinates.
    words = list(product(TRITS, repeat=6))
    states = {}
    for y in words:
        x = representation(y, (1, 0, 0))
        v = bits = 0
        for i in range(3):
            v ^= (x[2*i] % 2) + 2*(x[2*i+1] % 2)
            bits |= v << (2*i)
        states[y] = bits
    checks = 0
    for fixed in combinations(range(6), 3):
        histograms = defaultdict(Counter)
        for word, value in states.items():
            histograms[tuple(word[i] for i in fixed)][value] += 1
        for hist in histograms.values():
            assert hist.total() == 27
            fourier = [sum((-1)**((u & v).bit_count()) * w for v, w in hist.items())
                       for u in range(64)]
            assert sum(v*v for v in fourier) == 64*sum(w*w for w in hist.values())
            checks += 1
    print("Conditional Parseval identities", checks)


def guessed_entries():
    # Two unknown entry bits can depend on all data. A light path
    # sees only the first trit of each three-trit group. Verify the
    # union bound for adaptive guesses of the cumulative parity bits.
    words = list(product(TRITS, repeat=9))
    union = correct = 0
    for word in words:
        target = tuple(parity(word[:end]) for end in (3, 6, 9))
        actual = (parity(word), parity(word[1::2]))
        matches = []
        for entry in product(range(2), repeat=2):
            first = (word[0] + entry[0]) % 2
            second = (word[3] + first + entry[1]) % 2
            third = (word[6] + second) % 2
            if (first, second, third) == target:
                matches.append(entry)
        correct += int(actual in matches)
        union += len(matches)
    # Conditional on the probed trits each group contains two free
    # trits, so any required parity has probability at most 5/9.
    assert 0 < correct <= union
    assert Fraction(union, len(words)) <= 4 * Fraction(5, 9)**3
    print("Guessing on unrestricted words", len(words), "actual successes",
          correct, "sum over guesses", union)


def parameters():
    # Check integer rounding and constants on large symbolic sizes.
    cases = 0
    for d, c, r in product((1, 2, 9, 64), (0, 3, 37), (1, 23, 1000)):
        j0 = 1
        while j0*j0 < 1024*d*d*(c+d+2):
            j0 += 1
        for j in (j0, j0+2*r):
            a = (j*j-1).bit_length()
            q = 2**a
            k = q*q
            b = 12*a*a*q**6*d**4*3**d
            m = max((j+1)**16, 1152*b*q**3*d*d)
            assert q >= 1024*d*d*(c+d+2)
            for power in (3, 4):
                length = m//q**power
                assert (length//a)*4*a*q**4 >= m
                assert k*length*2*q*q >= m
                cap = m//(128*d*d) if power == 3 else 3*d*k*length
                assert 8*d*d*(cap + 2*d*k*length) <= q*k*length
                cases += 1
    print("Large parameter inequalities", cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    degree()
    cylinders()
    tables()
    cover()
    frequencies()
    posteriors()
    guessed_entries()
    parameters()
