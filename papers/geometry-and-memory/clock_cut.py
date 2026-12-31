"""Exact pooled binary reports on two nonisomorphic eight-site graphs.

At one frame the observation is the number of unlike neighbouring bits.
The hidden bits are independent and fair, with common retention rho.
"""
from collections import Counter
from itertools import product
from math import comb

COMMON = ("01", "17", "23", "24", "37", "46", "47", "56", "57", "67")
A = COMMON + ("12", "35")
B = COMMON + ("13", "25")
STATES = range(256)


def graph(names):
    edges = [tuple(map(int, name)) for name in names]
    assert len(set(edges)) == 12 and all(i < j for i, j in edges)
    nbr = [{j for e in edges if i in e for j in e if j != i} for i in range(8)]
    reached = {0}
    for _ in range(7):
        reached |= {v for u in reached for v in nbr[u]}
    assert reached == set(range(8))
    assert [i for i in range(8) if len(nbr[i]) == 1] == [0] and nbr[0] == {1}
    triangle = any(nbr[1] & nbr[i] for i in nbr[1])
    cut = [sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges) for s in STATES]
    return cut, triangle


def pairs(cut):
    # At lag l, each such assignment has probability
    # 2^-8 p^d (1-p)^(8-d) where p=(1-rho^l)/2.
    return Counter((cut[s], cut[t], (s ^ t).bit_count()) for s, t in product(STATES, repeat=2))


def triples(cut):
    # Conditional on the middle state, count end states by Hamming distance.
    locations = [i for i in STATES if cut[i] == 4]
    result = Counter()
    for s in locations:
        ds = Counter((s ^ t).bit_count() for t in locations)
        for i, j in product(ds, repeat=2):
            result[i+j] += ds[i]*ds[j]
    return result


if __name__ == "__main__":
    a, tri_a = graph(A)
    b, tri_b = graph(B)
    assert not tri_a and tri_b
    print("Only B has a triangle through the unique leaf's neighbour.")
    x, y = pairs(a), pairs(b)
    assert x == y and sum(x.values()) == 256**2
    print("All 65,536 ordered state pairs per graph agree by both cuts and distance.")
    u, v = triples(a), triples(b)
    delta = [u[i]-v[i] for i in range(17)]
    # For q=1-p the difference polynomial is 2^-8 * 4 p^4 q^4 (q^2-p^2)^4.
    assert delta == [4*(-1)**((i-4)//2)*comb(4, (i-4)//2)
                     if i in range(4, 13, 2) else 0 for i in range(17)]
    print("Differences for three cuts of size four by total distance:", *delta)
    print("Consecutive frames: P_A(4,4,4) - P_B(4,4,4) = rho^4 (1-rho^2)^4 / 16384.")
