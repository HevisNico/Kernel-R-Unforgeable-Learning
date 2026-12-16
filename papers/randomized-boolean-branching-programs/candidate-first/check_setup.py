"""Small exact checks for setup.tex. Requires check_walk.py and Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_walk import neighbour


def solutions(width, equations):
    """Count solutions of binary affine equations given by mask and RHS."""
    pivots = {}
    for mask, rhs in equations:
        while mask:
            i = mask.bit_length()
            if i not in pivots:
                pivots[i] = mask, rhs
                break
            a, b = pivots[i]
            mask ^= a
            rhs ^= b
        else:
            if rhs:
                return 0
    return 1 << (width - len(pivots))


def cells(r, s, prefix, answer, last, labels):
    """One prefix bit, one more read, syndrome t[:2], mask t[0] AND t[1]."""
    for u, v, leaf in product(range(2), repeat=3):
        if not (labels >> leaf) & 1:
            continue
        equations = [(1, u), (2, v)]
        for position, bit in ((prefix, answer), (last, leaf)):
            if position == r:
                if bit != s ^ (u & v):
                    break
            else:
                equations.append((1 << position, bit))
        else:
            if solutions(r, equations):
                yield equations


# Two input and output symbols over GF(4), in the basis (1, X) with X^2=X+1.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def apply_row(coeffs, t):
    return MUL[coeffs[0]][t & 3] ^ MUL[coeffs[1]][t >> 2]


def evaluate(symbols, t):
    return ((apply_row(symbols, t) ^ symbols[2])
            | ((apply_row(symbols[3:], t) ^ symbols[5]) << 2))


def moment(r, systems, m, y, prefix, mode):
    """Page 4 via elimination. Never materialize the inputs in the cells."""
    pair = mode == "second"
    kernel = mode == "kernel"
    width = 2 * r if pair else r
    terms = [(Fraction(1), eqs) for eqs in systems]
    if pair:
        terms = [(weight, eqs + [(z << r, b) for z, b in other])
                 for weight, eqs in terms for other in systems]
    if kernel:
        terms = [(Fraction(1), [])]

    for row in range(2):
        bits = min(2, m - 2 * row)
        if bits <= 0:
            continue
        known = prefix[3 * row:3 * row + 3]
        coeffs = known + (0,) * (3 - len(known))
        masks = [sum(((apply_row(coeffs, 1 << i) >> j) & 1) << i
                     for i in range(r)) for j in range(bits)]
        if len(known) == 3 and not kernel:
            rhs = (y >> (2 * row)) ^ coeffs[2]
            extra = [(mask << shift, (rhs >> j) & 1)
                     for shift in range(0, width, r) for j, mask in enumerate(masks)]
            terms = [(weight, eqs + extra) for weight, eqs in terms]
            continue

        p = Fraction(1, 1 << bits)
        if not pair and not kernel:
            terms = [(weight * p, eqs) for weight, eqs in terms]
            continue

        def diff(mask):
            return mask ^ (mask << r) if pair else mask

        equal = [(diff(1 << i), 0) for i in range(2 * len(known), r)]
        zero = [(diff(mask), 0) for mask in masks]
        # Base probability plus the correction when unknown columns agree.
        base, shared = (p * p, p) if pair else (p, Fraction(1))
        terms = [(weight * factor, eqs + extra) for weight, eqs in terms
                 for factor, extra in ((base, []), (-base, equal), (shared, equal + zero))]
    return sum(weight * solutions(width, eqs) for weight, eqs in terms)


def matrix_checks():
    rng = Random(94)
    cases = 0
    for r in (3, 4):
        for length in range(7):
            for _ in range(12):
                s, answer = rng.randrange(2), rng.randrange(2)
                first, last = rng.sample(range(r + 1), 2)
                labels = rng.randrange(1, 4)
                systems = list(cells(r, s, first, answer, last, labels))
                points = []
                for t in range(1 << r):
                    x = t | ((s ^ ((t & 1) & (t >> 1))) << r)
                    if ((x >> first) & 1) == answer and (labels >> ((x >> last) & 1)) & 1:
                        points.append(t)
                assert sum(solutions(r, eqs) for eqs in systems) == len(points)
                m = rng.randrange(1, r + 1)
                y = rng.randrange(1 << m)
                mask = (1 << m) - 1
                prefix = tuple(rng.randrange(4) for _ in range(length))
                den = 4**(6 - length)
                first_sum = second_sum = kernel_sum = 0
                for tail in product(range(4), repeat=6 - length):
                    coeffs = prefix + tail
                    hits = sum((evaluate(coeffs, t) & mask) == y for t in points)
                    first_sum += hits
                    second_sum += hits**2
                    offset = evaluate(coeffs, 0)
                    kernel_sum += sum(not ((evaluate(coeffs, t) ^ offset) & mask)
                                      for t in range(1 << r))
                for mode, value in (("first", first_sum), ("second", second_sum),
                                    ("kernel", kernel_sum)):
                    assert moment(r, systems, m, y, prefix, mode) == Fraction(value, den)
                cases += 1
    print(f"Affine cells, both conditional moments and kernel sizes verified in {cases} cases.")


def choose_matrix():
    """Greedy choices with a finite weighted cost, without asymptotic parameters."""
    r, longest = 4, 3
    tests = []
    for i, j in product(range(3), range(2)):
        systems = list(cells(r, 1, i, j, 4, 1 + i))
        m = i + 1
        mean = Fraction(sum(solutions(r, eqs) for eqs in systems), 1 << m)
        tests.append((systems, m, j, mean, 1 << i))

    def cost(prefix):
        rank_cost = moment(r, [], longest, 0, prefix, "kernel") / (1 << (r - longest)) - 1
        result = 0
        for systems, m, y, mean, weight in tests:
            first = moment(r, systems, m, y, prefix, "first")
            second = moment(r, systems, m, y, prefix, "second")
            result += weight * (rank_cost + (second - 2 * mean * first + mean**2) / 16)
        return result

    prefix = ()
    current = cost(prefix)
    for _ in range(6):
        options = [cost(prefix + (i,)) for i in range(4)]
        assert sum(options) == 4 * current
        current = min(options)
        prefix += (options.index(current),)
    counts = Counter(evaluate(prefix, t) & 7 for t in range(16))
    assert counts == {y: 2 for y in range(8)}
    print("All six greedy field choices satisfy the averaging identity and give full row rank.")


def walk_checks():
    # A two-bit starting point followed by three four-bit lazy steps.
    labels = [(False, False, False, True), (True, True, True, False)]

    def flag(vertex, time, test):
        return vertex == (int(labels[test][time]), (test + time) % 2)

    def simulate(word, test):
        vertex = word[0], word[1]
        hits = int(flag(vertex, 0, test))
        for time in range(1, 4):
            i = sum(word[2 + 4 * (time - 1) + j] << j for j in range(4))
            vertex = neighbour(*vertex, i, 2)
            hits += flag(vertex, time, test)
        return hits >= 3

    def completions(prefix):
        total = 0
        for test in range(2):
            mass = Counter()
            for v in product(range(2), repeat=2):
                if v[:len(prefix)] == prefix[:2]:
                    mass[v, int(flag(v, 0, test))] += 1
            for time in range(1, 4):
                at = 2 + 4 * (time - 1)
                fixed = prefix[at:at + 4]
                nxt = Counter()
                for (v, hits), count in mass.items():
                    for i in range(16):
                        if any((i >> j) & 1 != bit for j, bit in enumerate(fixed)):
                            continue
                        w = neighbour(*v, i, 2)
                        nxt[w, min(3, hits + flag(w, time, test))] += count
                mass = nxt
            total += sum(count for (_, hits), count in mass.items() if hits == 3)
        return total

    prefix = ()
    assert 0 < completions(prefix) < 1 << 14
    for length in range(15):
        actual = sum(simulate(prefix + tail, test) for tail in product(range(2), repeat=14-length)
                     for test in range(2))
        assert actual == completions(prefix)
        if length < 14:
            options = [completions(prefix + (i,)) for i in range(2)]
            assert sum(options) == actual
            prefix += (options.index(min(options)),)
    assert completions(prefix) == 0
    print("Walk counts match enumeration at all 15 visited prefixes. No final flag.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    matrix_checks()
    choose_matrix()
    walk_checks()
