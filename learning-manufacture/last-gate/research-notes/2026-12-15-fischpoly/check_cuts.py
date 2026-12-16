#!/usr/bin/env python3
"""Independent finite checks for the NOT comparison and dense test bounds.

Run with Python 3.10+ and assertions enabled. Uses only the standard library.
All truth tables for three inputs are stored as eight-bit integers.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are active.")

ALL = 255
INPUTS = tuple(sum(1 << x for x in range(8) if x >> i & 1) for i in range(3))


def monotone(table):
    for x in range(8):
        if table >> x & 1:
            for i in range(3):
                if not (table >> (x | (1 << i))) & 1:
                    return False
    return True


MONOTONE = tuple(map(monotone, range(256)))


def choices(n):
    for i in range(n):
        yield ("not", i, i)
    for i, j in combinations_with_replacement(range(n), 2):
        yield ("and", i, j)
        yield ("or", i, j)


def execute(program):
    wires = list(INPUTS)
    values = [0] * 8
    for op, i, j in program:
        if op == "not":
            gate = ALL ^ wires[i]
            values = [2 * z + (gate >> x & 1) for x, z in enumerate(values)]
        elif op == "and":
            gate = wires[i] & wires[j]
        else:
            gate = wires[i] | wires[j]
        wires.append(gate)
    return wires[-1], values


def compare(program, bits):
    """Freeze once, then add a single AND or OR for each saved NOT input."""
    wires = list(INPUTS)
    saved = []
    for op, i, j in program:
        if op == "not":
            bit = bits[len(saved)]
            saved.append((wires[i], bit))
            wires.append(ALL if bit else 0)
        elif op == "and":
            wires.append(wires[i] & wires[j])
        else:
            wires.append(wires[i] | wires[j])
    assert len(saved) == len(bits)
    assert all(MONOTONE[w] for w in wires)
    for gate_input, bit in reversed(saved):
        u = wires[-1]
        wires.append((gate_input | u) if bit else (gate_input & u))
        assert MONOTONE[wires[-1]]
    assert len(wires) == len(INPUTS) + len(program) + len(bits)
    return wires[-1]


def check_comparisons():
    programs = tests = unused = 0
    # Four additional gates, every choice of previous wires, including repeats.
    thresholds = [list(product((0, 1), repeat=i)) for i in range(5)]
    for program in product(*(choices(n) for n in range(3, 7))):
        programs += 1
        output, numbers = execute(program)
        count = sum(op == "not" for op, _, _ in program)
        for j, bits in enumerate(thresholds[count]):
            actual = compare(program, bits)
            expected = sum(1 << x for x, z in enumerate(numbers)
                           if z < j or (z == j and output >> x & 1))
            assert actual == expected
            tests += 1
            unused += j not in numbers
    print(f"{programs:,} programs, {tests:,} cut tables, {8*tests:,} input cases")
    print(f"{unused:,} thresholds absent from the actual NOT vectors")


def first_prime_above(x):
    p = x + 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


def check_bounds():
    """Use rational bounds, never enumerate the enormous full label spaces."""
    for t in (2, 4, 8, 16, 32, 64, 128):
        L = t.bit_length()
        p = first_prime_above(64 * t**2 * L)
        assert p <= 128 * t**2 * L and t <= 2**L
        S, M = 4**t, 8*t
        alpha = S * (2*(t-1))**t + (t-1) * p**(t-1)
        assert 4*alpha < p**t
        assert Fraction(alpha, p**t) < Fraction(1, (8*t*L)**t) + Fraction(1, 64*t*L)
        beta = Fraction(S * (t-1)**t, M**t)
        assert 2*(M-1)**M <= M**M
        assert p <= 2**(7 + 3*L) and M*t*(8 + 3*L) <= p
        accidental = Fraction(p**t, 2**(p//M))
        assert max(beta, accidental) <= Fraction(1, 2**t)
        assert beta + accidental <= Fraction(2, 2**t)
        print(f"t = {t:3}, L = {L}, p = {p:9,}, both dense bounds <= 2^-{t}")


def edges(batches):
    """Directed edges obtainable by inserting blocks in batch order."""
    prefix = 0
    for width in batches:
        for mask in range(1 << width):
            for i in range(width):
                if not (mask >> i & 1):
                    yield ((1 << prefix) - 1) | (mask << prefix), prefix + i
        prefix += width


def check_batches():
    """A small exact example, outside the prime range of the size theorem.

    POLY over F_3 with degree < 1 accepts iff one column is full.
    Use three independent uniform 3-by-3 matrices. Their joint rank is
    floor(total weight / 2), so a singleton helps only after odd weight.
    """
    hist = {}
    for y in range(512):
        full = any(all(y >> (3*i + j) & 1 for i in range(3)) for j in range(3))
        key = (full, y.bit_count())
        hist[key] = hist.get(key, 0) + 1
    assert sum(hist.values()) == 512
    assert sum(n for (full, _), n in hist.items() if not full) == 7**3
    for parity, count in enumerate([179, 170]):
        assert sum(n for (full, wt), n in hist.items()
                   if full or (wt + parity)//2 == 0) == count
    for batches in [(1, 1, 1), (2, 1), (1, 2), (3,)]:
        tests = list(edges(batches))
        assert len(tests) == len(set(tests)) == sum(b * 2**(b-1) for b in batches)
        failures = [0] * len(tests)
        good = 0
        for items in product(hist, repeat=3):
            mass = prod(hist[x] for x in items)
            accept = sum(int(full) << i for i, (full, _) in enumerate(items))
            rank = [sum(wt for i, (_, wt) in enumerate(items) if mask >> i & 1)//2
                    for mask in range(8)]
            ok = True
            for k, (mask, i) in enumerate(tests):
                larger = mask | (1 << i)
                if not (accept & mask) and (accept & larger or rank[mask] >= rank[larger]):
                    failures[k] += mass
                    ok = False
            if ok:
                assert not accept
                good += mass
        assert max(failures) == 179 * 512**2
        assert 512**3 - good <= sum(failures)
        if batches == (3,):
            assert good == (512 - 179)**3
        print(f"{batches}: {len(tests)} edges, {good:,} of {512**3:,} tuples work")
    K, w, u = 2**20, 32, 64
    assert K % w == 0 and Fraction(K * 2**w, 2**u) == Fraction(1, 4096)
    print("Batched bound for K = 2^20, w = 32, u = 64: 1/4096")


def check_fibers():
    """Exact random restriction experiment with p=5, t=3 and k=2.

    V is a 3-by-3 corner. Retain each visible cell with probability 2/3.
    A surviving graph with b visible cells gets a second, independent coin
    of probability (1/5)(3/2)^b. This toy example checks the moment
    calculation only. It is far outside the parameter range of the bound.
    """
    visible = list(product(range(3), repeat=2))
    free = sorted(set(product(range(5), repeat=2)) - set(visible))
    graphs = [frozenset((x, (a + b*x + c*x**2) % 5) for x in range(5))
              for a, b, c in product(range(5), repeat=3)]
    masks = [sum(1 << j for j, cell in enumerate(visible) if cell in g) for g in graphs]
    assert len(set(graphs)) == 125
    fibers = [(cells, [i for i, g in enumerate(graphs) if g.issuperset(cells)])
              for a in range(3) for cells in combinations(free, a)]
    # Accumulate raw moments with denominator 3^9 * 40^4.
    totals = [[0, 0, 0] for _ in fibers]
    for background in range(512):
        mass = 2**background.bit_count()
        probs = [(8, 12, 18, 27)[m.bit_count()] if m & background == m else 0
                 for m in masks]
        for (_, ids), row in zip(fibers, totals):
            # Elementary symmetric polynomials in the coin numerators.
            e1 = e2 = e3 = e4 = 0
            for i in ids:
                v = probs[i]
                e4 += v*e3
                e3 += v*e2
                e2 += v*e1
                e1 += v
            row[0] += mass * e1 * 40**3
            row[1] += mass * (e1 * 40 + 2*e2) * 40**2
            row[2] += mass * (e1 * 40**3 + 14*e2 * 40**2 + 36*e3 * 40 + 24*e4)
    assert sum(2**a.bit_count() for a in range(512)) == 3**9

    def joint(indices):
        """For each distinct graph, charge one coin. Shared cells are paid for once."""
        ids = set(indices)
        union = 0
        count = 0
        for i in ids:
            count += masks[i].bit_count()
            union |= masks[i]
        return Fraction(3, 2)**(count - union.bit_count()) / 5**len(ids)

    tuples = 0
    for (cells, ids), row in zip(fibers, totals):
        first, second, fourth = (Fraction(v, 3**9 * 40**4) for v in row)
        a = len(cells)
        assert len(ids) <= 5**(3-a)
        assert first == Fraction(len(ids), 5)
        assert second == sum(joint(pair) for pair in product(ids, repeat=2))
        assert fourth <= 15 * Fraction(3, 2)**12 * 5**(4*(2-a))
        if a == 2:
            assert fourth == sum(joint(tup) for tup in product(ids, repeat=4))
            tuples += len(ids)**4
    assert totals[0][0] == 25 * 3**9 * 40**4
    print(f"512 backgrounds, {len(fibers)} fibers, {tuples:,} ordered fourth-moment tuples")

    # Worst-case numerical envelope from Section 7, valid for t>=8, L>=3.
    upper = (Fraction(17, 512**2) + Fraction(16, 9*8) + Fraction(1, 2)
             + Fraction(3, 16) * Fraction(3, 5) + Fraction(1, 25))
    assert upper < Fraction(9, 10)


if __name__ == "__main__":
    check_comparisons()
    check_bounds()
    check_fibers()
    check_batches()
    print("All cut checks passed.")
