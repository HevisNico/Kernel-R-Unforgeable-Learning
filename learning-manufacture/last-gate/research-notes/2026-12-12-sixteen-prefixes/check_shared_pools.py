"""Finite checks for shared-pools.md. Python 3.10+ with assertions enabled."""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def sample(n):
    q = 1 << (n - 1).bit_length()
    return [tuple(((a & i).bit_count() & 1) ^ b for i in range(n))
            for a in range(q) for b in (0, 1)]


def parity_systems():
    count = 0
    for n in range(4, 9):
        triples = list(combinations(range(n), 3))
        words = sample(n)
        patterns = list(product((0, 1), repeat=3))
        for i, j, k in triples:
            observed = [(x[i], x[j], x[k]) for x in words]
            assert all(observed.count(p) == len(words) // 8 for p in patterns)

        for t in product((0, 1), repeat=n):
            # A clause is identified by its scope and unique falsifying pattern.
            parity = {}
            clauses = []
            for scope in triples:
                expected = sum(t[i] for i in scope) % 2
                forbidden = [p for p in patterns if sum(p) % 2 != expected]
                assert len(forbidden) == 4
                parity[scope] = 1 ^ (sum(forbidden[0]) % 2)
                clauses.extend((scope, p) for p in forbidden)
            for i in range(n):
                others = [j for j in range(n) if j != i][:3]
                answer = 0
                for a, b in combinations(others, 2):
                    answer ^= parity[tuple(sorted((i, a, b)))]
                assert answer == t[i]

            def failures(x):
                return [int((x[i], x[j], x[k]) == p) for (i, j, k), p in clauses]

            assert not any(failures(t))
            rows = [failures(x) for x in words]
            anchor = min(rows, key=sum)
            weights = [3 + miss for miss in anchor]
            assert 2 * sum(weights) <= 25 * len(triples)
            # K = 25 Q + 1. Count misses without storing the repeated list.
            width = 0
            for j, weight in enumerate(weights):
                misses = 24 * sum(row[j] for row in rows) + (len(words) + 1) * anchor[j]
                assert misses == weight * len(words) + anchor[j]
                width = max(width, (misses + weight - 1) // weight)
            assert 25 * width <= 25 * len(words) + 1 + sum(weights)
            count += 1
    assert count == 496
    print(count, "planted words, XOR recovery and endpoint lists checked")


def parity_distances():
    count = 0
    for n in range(4, 151):
        for d in range(n + 1):
            m = n - 2 * d
            bad = d * comb(n - d, 2) + comb(d, 3)
            assert 6 * (comb(n, 3) - 2 * bad) == m**3 - (3*n - 2)*m
            count += 1
    assert count == 11466
    print(count, "length and distance pairs checked")


def mixture():
    count = 0
    for i in range(1, 501):
        h = Fraction(i, 1000)
        probability = (2 + h) / (6 - 3*h)

        def mean(fn):
            return probability * fn(h) + (1 - probability) * fn(-h / 2)

        assert mean(lambda r: r) == mean(lambda r: r*r)
        assert mean(lambda r: r**3) >= h**3 / 4
        for j in (1, 2, 3):
            assert mean(lambda r: (1-r)**j * (1+r)**(3-j)) <= 1 - h**3 / 4
            count += 1
    assert count == 1500
    print(count, "clause bounds checked using rational arithmetic")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parity_systems()
    parity_distances()
    mixture()
