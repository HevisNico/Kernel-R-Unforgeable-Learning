"""Independent finite tests for the five papers without their companion programs."""
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from random import Random

import numpy as np

from check_local_claims import a5_table


def s3_table():
    group = list(permutations(range(3)))
    return np.array([[group.index(tuple(x[j] for j in y)) for y in group] for x in group])


def rank_mod(values, prime):
    a = values.copy() % prime
    r = 0
    for col in range(a.shape[1]):
        hits = np.flatnonzero(a[r:, col])
        if not len(hits):
            continue
        pivot = r + hits[0]
        a[[r, pivot]] = a[[pivot, r]]
        a[r] = a[r] * pow(int(a[r, col]), -1, prime) % prime
        rest = a[r+1:, col:]
        rest[:] = (rest - rest[:, :1] * a[r, col:]) % prime
        r += 1
    return r


def fibre_ranks(table, expected):
    q = len(table)
    inverse = (table == 0).argmax(axis=1)
    # One constant and all nonidentity one-hot indicators in each slot.
    matrix = np.zeros((q*q, 1 + 3*(q-1)), dtype=np.int64)
    matrix[:, 0] = 1
    for row, (x, y) in enumerate(product(range(q), repeat=2)):
        for slot, letter in enumerate((x, y, inverse[table[x, y]])):
            if letter:
                matrix[row, slot*(q-1) + letter] = 1
    ranks = [rank_mod(matrix, p) for p in (2, 3, 5, 7)]
    assert ranks == expected
    print("Three-letter fibre ranks", q, ranks)


def cycle_count(order):
    # Compose the inverse of (0 1 ... d) with (0 pi_1 ... pi_d).
    path = (0,) + tuple(i + 1 for i in order)
    successor = dict(zip(path, path[1:] + (0,)))
    remaining = set(path)
    count = 0
    while remaining:
        x = min(remaining)
        count += 1
        while x in remaining:
            remaining.remove(x)
            x = (successor[x] - 1) % len(path)
    return count


def order_probabilities(table, arity, dimensions):
    q = len(table)
    letters = np.indices((q,) * arity).reshape(arity, -1)

    def evaluate(order):
        value = 0
        for position in order:
            value = table[value, letters[position]]
        return value

    base = evaluate(range(arity))
    for order in permutations(range(arity)):
        observed = int(np.count_nonzero(evaluate(order) == base))
        power = 1 + cycle_count(order) - arity
        expected = sum(Fraction(d)**power for d in dimensions) / q
        assert Fraction(observed, q**arity) == expected
    return factorial(arity) * q**arity


def projections():
    # Compare inclusion-exclusion with direct Walsh truncation, scaled by 2^s.
    rng = Random(32)
    count = 0
    for s in range(1, 7):
        n = 1 << s
        values = [rng.randrange(-7, 8) for _ in range(n)]
        masks = range(n)
        signs = np.array([[(-1)**((i & j).bit_count()) for j in masks] for i in masks])
        spectrum = signs @ values
        averages = np.array([[sum(values[y] for y in masks if not ((x ^ y) & u))
                              * (1 << u.bit_count()) for x in masks] for u in masks])
        for h in range(s + 1):
            direct = signs @ [v if i.bit_count() <= h else 0 for i, v in enumerate(spectrum)]
            formula = sum((-1)**(t.bit_count() - u.bit_count()) * averages[u]
                          for t in masks if t.bit_count() <= h
                          for u in masks if (u & t) == u)
            assert np.array_equal(direct, formula)
            count += 1
    assert count == 27
    print("Block projections", count)


def masking(table):
    q = len(table)
    inverse = (table == 0).argmax(axis=1)
    a, v, y = np.indices((q, q, q))
    recovered = table[y, inverse[v]]
    assert np.array_equal(recovered == a, y == table[a, v])
    # On a valid row with y fixed both masks occur equally often as v varies.
    for symbol in range(q):
        assert np.count_nonzero(table[symbol, inverse] < q//2) == q//2
    print("Masked comparisons", a.size)


def phase_decoder(table, exponent):
    # The decoder below gets only two base products and their substitutions.
    q = len(table)
    inv = (table == 0).argmax(axis=1)
    rng = Random(1405)

    def word(xs):
        y = 0
        for x in xs:
            y = table[y, x]
        return int(y)

    def decode(d, bases, values, replacements):
        anchor = 2*d
        phases = [[0] * exponent for _ in range(anchor+1)]
        for k, base in enumerate(bases):
            prefix = [0]
            for i in range(d):
                delta = table[replacements[k, i, anchor], inv[values[k]]]
                prefix.append(table[prefix[-1], delta])
            power = table[prefix[-1], values[k]]
            if k:
                assert power == anchor_power
            anchor_power = power
            for j in range(anchor):
                if j in base:
                    continue
                for i in range(exponent):
                    delta = table[replacements[k, i, j], inv[values[k]]]
                    phases[j][i] = word([prefix[i], delta, inv[prefix[i+1]]])
        for c in range(q):
            if word([c] * d) != anchor_power:
                continue
            if all(word([c, row[i-1], inv[c]]) == row[i]
                   for row in phases for i in range(1, exponent)):
                yield [int(table[row[0], c]) for row in phases]

    ambiguous = 0
    for d in (60, 61, 64):
        n = 2*d + 1
        bases = [list(range(d)), list(range(d, 2*d))]
        for kind in range(3):
            z = [rng.randrange(q) for _ in range(n)]
            if kind == 1:
                z = [z[0]] * n
            if kind == 2:
                z = [0] * (n-2) + [1, 2]
            values = [word(z[i] for i in base) for base in bases]
            replies = {}
            for k, base in enumerate(bases):
                for j in range(n):
                    if j in base:
                        continue
                    for i in range(d if j == 2*d else exponent):
                        query = base[:i] + [j] + base[i+1:]
                        replies[k, i, j] = word(z[t] for t in query)
            candidates = list(decode(d, bases, values, replies))
            assert z in candidates
            ambiguous += len(candidates) > 1
            holdout = [rng.sample(range(n), d) for _ in range(20)]
            for w in candidates:
                for query in holdout:
                    assert word(w[t] for t in query) == word(z[t] for t in query)
    return ambiguous


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run these checks.")
    a5, s3 = a5_table(), s3_table()
    fibre_ranks(a5, [178] * 4)
    fibre_ranks(s3, [15, 16, 16, 16])
    pairs = order_probabilities(a5, 3, (1, 3, 3, 4, 5))
    pairs += order_probabilities(s3, 4, (1, 1, 2))
    assert pairs == 1327104
    print("Word and order pairs", pairs)
    projections()
    masking(a5)
    cyclic = np.add.outer(np.arange(60), np.arange(60)) % 60
    total = phase_decoder(a5, 30) + phase_decoder(cyclic, 60)
    assert total > 0
    print("Two-base cases 18, ambiguous", total)
