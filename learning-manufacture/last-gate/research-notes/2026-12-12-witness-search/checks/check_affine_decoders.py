"""Finite checks for the affine decoder note. Run with Python and NumPy."""
from itertools import combinations, product
from math import exp

from check_prediction import group


mul = group().tolist()
inv = [row.index(0) for row in mul]
for u, v, tail in product(range(60), repeat=3):
    y = mul[mul[u][v]][tail]
    assert mul[mul[inv[u]][y]][inv[tail]] == v
print("Star triples", 60**3)


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            h = v.bit_length() - 1
            if h not in pivots:
                pivots[h] = v
                break
            v ^= pivots[h]
    return list(pivots.values())


def times_difference(x, g):
    y = x
    while x:
        bit = x & -x
        y ^= 1 << mul[bit.bit_length()-1][g]
        x ^= bit
    return y

B = basis((1 << g) ^ 1 for g in range(60))
ranks = [len(B)]
for d in range(2, 10):
    B = basis(times_difference(x, g) for x in B for g in range(60))
    assert all(x.bit_count() % 2 == 0 for x in B)
    ranks.append(len(B))
assert ranks == [59]*9
print("Ideal ranks", ranks)


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1) & x


def closure(x, edges):
    old = -1
    while old != x:
        old = x
        for e in edges:
            if (e & ~x).bit_count() == 1:
                x |= e
    return x

V = 31
sets = list(subsets(V))
rows = [sum(1 << i for i in triple) for triple in combinations(range(5), 3)]
cases = minimum = 0
for mask in range(1 << len(rows)):
    edges = [e for i, e in enumerate(rows) if mask >> i & 1]
    cl = {j: closure(j, edges) for j in sets}
    cost = {x: min(j.bit_count() for j in sets if not (x & ~cl[j]))
            for x in sets}
    u = cost[V]
    for s in sets:
        if cl[s] != V:
            continue
        cases += 1
        minimum += int(s.bit_count() == u)
        bad = 0
        for t in subsets(s):
            assert cost[t] + cost[s ^ t] >= u
            assert all(cost[t] <= j.bit_count() + (t & ~cl[j]).bit_count()
                       for j in sets)
            assert all(0 <= cost[t | (1 << i)] - cost[t] <= 1
                       for i in range(5))
            if s.bit_count() == u:
                assert cost[t] == t.bit_count()
            bad += int(4 * cost[t] < u)
        assert bad / 2**s.bit_count() <= exp(-u*u / (8*s.bit_count()))
print("Hosts, generating sets, minimum sets", 2**len(rows), cases, minimum)

# Fourier expansion of the agreement indicator for all error patterns.
for err in range(256):
    total = sum((-1)**((err & t).bit_count()) for t in range(256))
    assert total == 256 * int(err == 0)
print("Error patterns", 256)

# Four distinct keys in F_2^3, four address bits, all linear maps.
keys = (1, 2, 3, 7)
isolated = [0]*len(keys)
for cols in product(range(16), repeat=3):
    addresses = (*cols, cols[0] ^ cols[1] ^ cols[2])
    for i, a in enumerate(addresses):
        isolated[i] += int(addresses.count(a) == 1)
assert min(isolated) >= (1 - 3/16) * 16**3
print("Isolations per key out of 4096", isolated)
