"""Blind recovery from two moment sequences, with exact rational arithmetic.

The test grid uses reciprocal primes for vertex retentions. The decoder only
uses that all its polynomial roots are positive integers on this grid.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)


def pool(n, edges, ticks, rates):
    """Propagate raw moments of one pooled scalar over hidden sign states."""
    words = range(2**n)
    value = [sum((-1)**(((x >> i) ^ (x >> j)) & 1) for i, j in edges)
             for x in words]
    scale = 2**n
    data = [[int(j == 0)] * len(words) for j in range(5)]
    out = [(F(0), F(0))]
    for step in range(ticks):
        if step:
            for i, p in enumerate(rates):
                for row in data:
                    for low in words:
                        high = low ^ (1 << i)
                        if low < high:
                            a, b = row[low], row[high]
                            t = (a+b)*p
                            row[low], row[high] = t+(a-b), t-(a-b)
                scale *= 2*p
        for j in range(4, 0, -1):
            for x in words:
                data[j][x] += sum(comb(j, k)*data[k][x]*value[x]**(j-k)
                                  for k in range(j))
        assert not sum(data[1]) and sum(data[0]) == scale
        out.append((F(sum(data[2]), 2*scale), F(sum(data[4]), 24*scale)))
    pairs = out[1:]
    Random(n+100*len(edges)).shuffle(pairs)
    return pairs


def roots(seq, bound):
    """Find reciprocal bases by the first dependence of Hankel columns."""
    assert len(seq) >= 2*bound
    basis = []
    for j in range(bound+1):
        col = list(seq[j:j+bound]) + [F(i == j) for i in range(bound+1)]
        for pivot, vector in basis:
            if col[pivot]:
                mul = col[pivot]
                col = [a-mul*b for a, b in zip(col, vector)]
        pivot = next((i for i in range(bound) if col[i]), None)
        if pivot is None:
            poly = col[bound:bound+j+1]
            break
        basis.append((pivot, [x/col[pivot] for x in col]))
    assert all(not sum(a*b for a, b in zip(poly, seq[k:]))
               for k in range(len(seq)-j))
    if j == 0:
        return set()
    coeffs = [x/poly[0] for x in poly]
    assert all(a.denominator == 1 for a in coeffs)
    values = list(map(int, coeffs))
    out = set()
    for x in range(1, 100000):
        p = 0
        for c in values:
            p = p*x+c
        if not p:
            out.add(x)
            if len(out) == j:
                return out
    raise AssertionError("Unexpected root on the reciprocal-integer test grid")


def decode(pairs):
    out = [(F(0), F(0))] + sorted(pairs)
    assert all(x[0] < y[0] for x, y in zip(out, out[1:]))
    # On this sign grid the single-frame variance is m.
    m = int(out[1][0]*2)
    u, v = zip(*out)

    def spans(a):
        return [a[i+1]-2*a[i]+a[i-1] for i in range(1, len(a)-1)]

    labels = roots(spans(u), m)
    assert len(labels) == m
    series = spans(v)
    for x in [1] + sorted(labels)*3:
        series = [x*b-a for a, b in zip(series, series[1:])]
    poles = roots(series, m*m+m)
    contact = {e: set() for e in labels}
    for e, f in combinations(labels, 2):
        if e*f not in poles:
            contact[e].add(f)
            contact[f].add(e)
    wedges = poles - {e*f for e, f in combinations(labels, 2)}
    triples = {}
    for c in combinations(sorted(labels), 3):
        if not all(contact[e] == set(c)-{e} for e in c):
            continue
        tests = {F(e, f) for e in c for f in c if e != f}
        products = {e*f for e, f in combinations(c, 2)}
        # Invert all labels throughout, including the candidate monomials.
        predicted = {prod(F(i)**j for i, j in zip(c, exp))
                     for exp in product((-1, 0, 1), repeat=3)}
        keep = {b for b in wedges if b*b not in predicted}
        triples[c] = any(F(b, d) in tests or F(b*b, d) in products
                         for b in keep for d in keep if b != d)
    return contact, triples


def check(edges):
    m = len(edges)
    n = 1+max(max(e) for e in edges)
    rates = PRIMES[:n]
    names = {rates[u]*rates[v]: {u, v} for u, v in edges}
    out = pool(n, edges, 2*m*m+5*m+2, rates)
    contact, triples = decode(out)
    assert contact == {e: {f for f in names if e != f and names[e] & names[f]}
                       for e in names}
    expected = {c: bool(set.intersection(*(names[e] for e in c)))
                for c in combinations(sorted(names), 3)
                if all(contact[e] == set(c)-{e} for e in c)}
    assert triples == expected
    return list(triples.values())


if __name__ == "__main__":
    pairs = tuple(combinations(range(4), 2))
    claw = ((0, 1), (0, 2), (0, 3))
    triangle = ((0, 1), (1, 2), (2, 0))

    def shift(edges, k):
        return tuple((i+k, j+k) for i, j in edges)

    examples = [edges for m in range(1, 7) for edges in combinations(pairs, m)]
    examples += [claw+shift(triangle, 4), triangle+shift(triangle, 3),
                 ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0)),
                 ((0, 1), (2, 3), (4, 5))]
    outcomes = [x for edges in examples for x in check(edges)]
    print("Line graphs recovered from shuffled pairs of pooled moments:", len(examples))
    print("Isolated three-cliques classified as claws:", sum(outcomes))
    print("Isolated three-cliques classified as triangles:", len(outcomes)-sum(outcomes))
    print("All recovered contacts and exceptional components agree exactly.")
