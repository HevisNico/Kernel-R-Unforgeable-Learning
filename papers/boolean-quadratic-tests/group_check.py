"""Independently check the anchored third-difference rank from Kernel R.
Standard library only. The identity has index 0. No repository code required.
"""
from itertools import permutations, product
from random import Random


def sign(x):
    return sum(a > b for i, a in enumerate(x) for b in x[i + 1:]) % 2


def multiply(x, y):
    return tuple(x[j] for j in y)


def group(n, alternating):
    G = [g for g in permutations(range(n)) if not alternating or sign(g) == 0]
    index = {x:i for i, x in enumerate(G)}
    mul = [[index[multiply(x, y)] for y in G] for x in G]
    return G, mul


def rank(G, mul, p):
    size = len(G)
    cap = size - 1
    parity = list(map(sign, G))
    if p == 2 and any(parity):
        # Nonzero anchored character annihilates every third difference.
        if not all(parity[mul[a][b]] == (parity[a] ^ parity[b])
                   for a, b in product(range(size), repeat=2)):
            raise ValueError("invalid parity certificate")
        cap -= 1
    pivots = {}
    order = list(range(1, size))
    Random(411).shuffle(order)
    for x, y, z in product(order, repeat=3):
        vec = [0] * size
        for t in (mul[mul[x][y]][z], x, y, z):
            vec[t] += 1
        for t in (mul[x][y], mul[x][z], mul[y][z], 0):
            vec[t] -= 1
        # The value of the function at the group identity is anchored to 0.
        for j in range(1, size):
            a = vec[j] % p
            if not a:
                continue
            if j in pivots:
                for k, v in pivots[j]:
                    vec[k] = (vec[k] - a * v) % p
            else:
                ai = pow(a, -1, p)
                pivots[j] = [(k, vec[k] * ai % p) for k in range(j, size) if vec[k] % p]
                break
        if len(pivots) == cap:
            break
    return len(pivots)


if __name__ == "__main__":
    print("Group   Columns    D3 rank mod 2 / 3 / 5")
    for n, alt in [(3, False), (4, True), (5, True), (5, False)]:
        G, mul = group(n, alt)
        ranks = [rank(G, mul, p) for p in (2, 3, 5)]
        name = ('A' if alt else 'S') + str(n)
        print(f"{name:5}   {len(G) - 1:5}      " + " / ".join(map(str, ranks)))
        expected = {"S3": [4, 5, 5], "A4": [11, 9, 11], "A5": [59, 59, 59], "S5": [118, 119, 119]}
        if ranks != expected[name]:
            raise AssertionError(f"Unexpected third-difference rank for {name}")
