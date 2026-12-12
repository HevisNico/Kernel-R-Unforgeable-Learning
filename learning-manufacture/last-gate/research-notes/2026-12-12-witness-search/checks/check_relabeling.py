"""Finite checks for the 60-way control. Python 3.10+."""
from itertools import permutations, product, combinations
from fractions import Fraction
from collections import Counter


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length()-1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def check_cube():
    evaluations = [[],[]]
    count = 0
    for bits in product(range(2),repeat=8):
        a,b,c,p,q,r,v,w = bits
        B = a*b*c ^ a*p ^ b*q ^ c*r ^ v*w
        vector = (1,)+bits+tuple(x*y for x,y in combinations(bits,2))
        evaluations[B].append(sum(t<<i for i,t in enumerate(vector)))
        for A, T0 in product(range(2),repeat=2):
            last = (A*a)*b
            readout = A*T0 ^ last*c ^ (A*a)*p ^ (A*b)*q ^ (A*c)*r ^ (A*v)*w
            assert readout == A*(T0 ^ B)
            count += 1
    assert list(map(len,evaluations)) == [136,120]
    assert list(map(rank,evaluations)) == [37,37]
    print(count, "readout checks and both quadratic ranks 37")


def check_majority():
    for d in range(1,6):
        n = 2*d+1
        lower = [m for m in range(1<<n) if m.bit_count() <= d]
        for half in [lower,[(1<<n)-1-m for m in lower]]:
            vectors = [sum(1<<i for i,m in enumerate(lower) if (x&m)==m) for x in half]
            assert rank(vectors) == len(lower)
    print("10 full-rank majority halves")


def check_masks():
    for r,t in product(range(30),range(2)):
        labels = [((r+u)%30,t^v) for u,v in product(range(30),range(2))]
        assert len(set(labels)) == 60
    failure = Fraction(13,15)**6
    assert failure < Fraction(1,2)
    centered = {0: -failure/(1-failure), 1: Fraction(1)}
    weights = {0: 1-failure, 1: failure}
    for size in range(1,7):
        density = {}
        for bits in product(range(2),repeat=size):
            h = Fraction(1)
            for bit in bits:
                h *= centered[bit]
            density[bits] = 1-h
            assert 0 <= 1-h <= 2
        assert density[(1,)*size] == 0
        for coords in product((0,1,None),repeat=size):
            if None not in coords:
                continue
            total = Fraction()
            for bits,p in density.items():
                if any(c is not None and b!=c for c,b in zip(coords,bits)):
                    continue
                prob = Fraction(1)
                for c,b in zip(coords,bits):
                    if c is None:
                        prob *= weights[b]
                total += p*prob
            assert total == 1
    print("60 translations and every partial conditioning through six frame units")


def mul(x,y):
    return tuple(x[j] for j in y)


def inv(x):
    return tuple(x.index(i) for i in range(5))


def conj(s,x):
    return mul(mul(s,x),inv(s))


def check_group():
    ident = tuple(range(5))
    G = [p for p in permutations(ident)
         if sum(a>b for a,b in combinations(p,2)) % 2 == 0]
    def order(x):
        y = ident
        for j in range(1,6):
            y = mul(x,y)
            if y == ident:
                return j
        raise AssertionError
    assert len(G)==60
    counts = Counter(map(order,G))
    assert counts[3]==20 and counts[5]==24
    successful = [(a,b) for a,b in product(G,repeat=2) if order(a)==3 and order(b)==5]
    assert Fraction(len(successful),3600) == Fraction(2,15)
    for a,b in successful:
        assert sum(mul(s,a)==mul(a,s) and mul(s,b)==mul(b,s) for s in G)==1
    # One successful pair and a full balanced tuple both have trivial stabilizers.
    for x in (successful[0],tuple(G)):
        orbit = {tuple(conj(s,t) for t in x) for s in G}
        assert len(orbit)==60
        canonical = min(orbit)
        anchors = {tuple(conj(s,t) for t in canonical):s for s in G}
        labels = [mul(anchors[t],G[11]) for t in orbit]
        assert set(labels)==set(G)
    print("480 trivial pair stabilizers and two regular conjugation orbits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    check_cube()
    check_majority()
    check_masks()
    check_group()
