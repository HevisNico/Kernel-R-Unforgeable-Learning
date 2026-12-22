#!/usr/bin/env python3
"""Exact finite checks for One clue for an entire history. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def aligned_lists(words, q, n):
    """Enumerate all aligned lists, sorting by the first coordinate."""
    index = {x: j for j, x in enumerate(words)}
    for tail in product(permutations(range(q)), repeat=n-1):
        yield tuple(index[row] for row in zip(range(q), *tail))


def tables(q, n, size):
    words = list(product(range(q), repeat=n))
    aligned = list(aligned_lists(words, q, n))
    columns = [[j for j, word in enumerate(words) if word[i] == a]
               for i in range(n) for a in range(q)]
    checked = anonymous = tight = 0
    for sample in combinations_with_replacement(range(len(words)), size):
        weights = [0]*len(words)
        for j in sample:
            weights[j] += 1
        highest = max(sum(weights[j] for j in col) for col in columns)
        top = sorted(range(len(words)), key=weights.__getitem__, reverse=True)[:q]
        miss = size-sum(weights[j] for j in top)
        outside = size-max(sum(weights[j] for j in row) for row in aligned)
        kept = []
        for j in top:
            if all(all(a != b for a, b in zip(words[j], words[k])) for k in kept):
                kept.append(j)
        greedy = size-sum(weights[j] for j in kept)
        defect = q*highest-size
        rhs = (2*q-1)*miss+(q-1)*defect
        check(miss <= outside <= greedy and q*greedy <= rhs, (q, n, sample))
        checked += 1
        if defect == 0:
            anonymous += 1
            # Exponentiate e_align <= H(S|X=x)-log2(q). All integer arithmetic.
            check(2**outside*q**size*prod(w**w for w in weights if w) <= size**size,
                  "entropy bound")
        if q*outside == rhs > 0:
            tight += 1
    return checked, anonymous, tight


def balanced_three():
    """Enumerate uniform ternary columns with six labelled samples."""
    words = list(product(range(3), repeat=3))
    aligned = list(aligned_lists(words, 3, 3))
    first = (0, 0, 1, 1, 2, 2)
    cols = sorted(set(permutations(first)))
    laws = set()
    for b, c in product(cols, repeat=2):
        law = Counter(zip(first, b, c))
        laws.add(tuple(law[w] for w in words))
    for w in laws:
        miss = 6-sum(sorted(w, reverse=True)[:3])
        outside = 6-max(sum(w[j] for j in row) for row in aligned)
        check(3*outside <= 5*miss, "ternary list")
        check(2**outside*3**6*prod(a**a for a in w if a) <= 6**6, "ternary entropy")
    return len(laws)


def round_robin(q):
    """Two sharp examples on the same set of words, page 6."""
    size = 2*q
    n = size-1
    rows = [[None]*n for _ in range(size)]
    for t in range(n):
        rows[n][t] = rows[t][t] = 0
        for j in range(1, q):
            rows[(t-j) % n][t] = rows[(t+j) % n][t] = j
    for col in zip(*rows):
        check(Counter(col) == {a: 2 for a in range(q)}, "column counts")
    for x, y in combinations(rows, 2):
        check(sum(a == b for a, b in zip(x, y)) == 1, "unique meeting")
    # Thus an aligned list contains at most one supported word, and
    # every single word can be extended to such a list.
    for support in (size, q):
        highest = max(max(Counter(c).values()) for c in zip(*rows[:support]))
        outside, miss, defect = support-1, support-q, q*highest-support
        check(q*outside == (2*q-1)*miss+(q-1)*defect, "attainment")
        if q <= 3:
            words = list(product(range(q), repeat=n))
            mass = Counter(map(tuple, rows[:support]))
            best = max(sum(mass[words[j]] for j in r) for r in aligned_lists(words, q, n))
            check(best == 1, "direct aligned optimum")


def single_answers(q, count):
    """Column a holds the q cue counts for the true position a."""
    cols = []
    for multiset in combinations_with_replacement(range(q), count):
        cols.append(tuple(multiset.count(i) for i in range(q)))
    perms = list(permutations(range(q)))
    n = 0
    for table in product(cols, repeat=q):
        optimal = sum(max(row) for row in zip(*table))
        bijective = max(sum(table[p[i]][i] for i in range(q)) for p in perms)
        mass = q*count
        check(2*(mass-bijective) <= 3*(mass-optimal), "permutation rounding")
        n += 1
    return n


def repeated_source():
    """Check all signs of two sources, including reuse and a broken link."""
    signs = (-1, 1)
    first = Counter()
    for theta, u, other, side in product(signs, repeat=4):
        left, right = (theta*u, other) if side == 1 else (other, theta*u)
        m, g = u*(left-right)//2, u*(left+right)//2
        if left == right:
            check(g == theta and m == 0, "calibration")
        else:
            check(m == theta*side and g == 0, "record")
            first[u, left, right, side] += 1
    for u, left in product(signs, repeat=2):
        check(first[u, left, -left, 1] == first[u, left, -left, -1], "prior symmetry")
    histories = 0
    for n in range(1, 11):
        joint = Counter()
        for s in product(signs, repeat=n):
            for theta in signs:
                x = tuple(theta*i for i in s)
                joint[x, s] += 1
                check(tuple(i*theta for i in x) == s, "all answers")
                for j in range(n):
                    check(tuple(x[j]*i*s[j] for i in x) == s, "any reference")
                # Reuse after n steps with no clue, lambda=2/3.
                z = theta*Fraction(2, 3)**n
                check(all(z*i*a > 0 for i, a in zip(x, s)), "return")
                check(sum(x[0]*new == s[0] for new in signs) == 1, "broken link")
                histories += 1
        check(len(joint) == 2**(n+1), "joint support")
        for (x, s), count in joint.items():
            check(joint[x, tuple(-a for a in s)] == count, "complement")
    return histories


def main():
    stats = [tables(*args) for args in ((2, 3, 8), (2, 4, 6), (3, 2, 6), (3, 3, 4))]
    count, uniform, tight = map(sum, zip(*stats))
    print(f"Integer tables: {count}, anonymous: {uniform}, nonzero sharp cases: {tight}")
    print(f"Additional balanced ternary tables: {balanced_three()}")
    for q in range(2, 33):
        round_robin(q)
    print("Both sharpness constructions verified for q = 2..32")
    singles = sum(single_answers(*args) for args in ((2, 6), (3, 3), (4, 2)))
    print(f"Single-position tables checked against all bijections: {singles}")
    print(f"Binary histories with both orientations through n=10: {repeated_source()}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
