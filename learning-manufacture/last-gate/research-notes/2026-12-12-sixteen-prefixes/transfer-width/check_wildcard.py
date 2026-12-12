"""Finite checks for wildcard-width.md. Run with Python 3.10+ and assertions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
import random

import anchored
import wildcard
import width_lists as wl
from transfer_families import build, cubic, defects


rng = random.Random(631225)


def tables(n):
    # Fold antipodal pairs. A 2 denotes a wildcard.
    for a in product(range(3),repeat=2**(n-1)):
        yield [int(b==1) for b in a]+[int(b==0) for b in a[::-1]]


def test_fourier():
    # Two labels on the left, three on the right, one double fiber.
    # Bit 1 encodes sign -1. Compare exact expectations on all folded tables.
    count = 0
    for pi in [(0,1,1),(1,0,1)]:
        for e in [Q(1,4),Q(1,9)]:
            for Btab in tables(3):
                hat = [Q(sum(b*(-1)**((g&s).bit_count()) for g,b in enumerate(Btab)),8)
                       for s in range(8)]
                assert sum(x*x for x in hat)==hat[0]
                real, pred = [], []
                for f in range(4):
                    p = [e if f>>x&1 else Q(1) for x in pi] # Pr(h_y=-1)
                    exact = sum(prod(t if h>>i&1 else 1-t for i,t in enumerate(p))*
                                Q(sum(Btab[g]*Btab[g^h] for g in range(8)),8) for h in range(8))
                    spectral = sum(b*b*prod(1-2*t for i,t in enumerate(p) if s>>i&1)
                                   for s,b in enumerate(hat))
                    assert exact==spectral
                    real.append(exact)
                    pred.append(spectral-hat[0]**2)
                for Atab in tables(2):
                    av = Q(sum(Atab),4)
                    failure = sum(a*b for a,b in zip(Atab,real))/4
                    centered = sum(a*b for a,b in zip(Atab,pred))/4
                    assert failure == av*hat[0]**2+centered
                    count += 1
            for y in range(3):
                for f,g,h in product(range(4), range(8), range(8)):
                    if any(not (f>>x&1) and not (h>>i&1) for i,x in enumerate(pi)):
                        continue
                    assert (f>>pi[y]&1) or (g>>y&1) or ((g^h)>>y&1)
    print(f'Inner test checked on {count} table pairs with parameters, including completeness.')


def spine():
    labels = list(product(range(7),repeat=3))
    e = Q(1,4)
    for n in [2,3,7,8,15,49,51,100,343]:
        S = rng.sample(labels,n)
        W, path = S, []
        while len(W)>1:
            i = next(i for i in range(3) if len({x[i] for x in W})>1)
            a = Counter(x[i] for x in W).most_common(1)[0][0]
            path.append((i,next(x for x in W if x[i]!=a)))
            W = [x for x in W if x[i]==a]
        assert 7**len(path)>=n
        avg = Q(0)
        for coords in product(range(3),repeat=3):
            def image(x):
                return tuple((v>>c)&1 for v,c in zip(x,coords))
            good = sum(image(w)[i]!=image(W[0])[i] for i,w in path)
            z = len({image(x) for x in S})
            assert z >= good+1
            avg += (1-e)**z/27
        assert avg <= (1-e/3)**len(path)
    print('Projection checked on 9 set sizes and all 27 coordinate choices.')


def instance(n):
    word = {i: rng.randrange(2) for i in range(1,n+1)}
    formula = []
    while len(formula) < 4*n:
        c = tuple(i*rng.choice((-1,1)) for i in rng.sample(list(word),3))
        if anchored.true(c, word):
            formula.append(c)
    return formula, word


def verify(formula, k, words):
    rows, pos, s, parts = build(formula, k)
    transfer, supports = wl.compile_transfer(rows, s, wl.original_targets(formula, k, words))
    costs = [(sum(wl.fails(c,z) for z in words)+4)//5 for c in formula]
    costs.extend(sum(z[v] == "*" for z in words) for v in words[0])
    assert max(costs) == max(map(len, supports))
    for i, (x, word) in enumerate(zip(wl.original_probes(parts), words, strict=True)):
        y = transfer(x)
        assert x[1] == 0 and y[1] == 1
        assert defects(rows, x) == {s+i}
        assert defects(rows, y) == {j for j, a in enumerate(supports) if s+i in a}
        for v in word:
            pair = y[pos[v]], y[pos[-v]]
            assert {(0,1): 0, (1,0): 1, (1,1): "*"}[pair] == word[v]
    for _ in range(20):
        x = {abs(v): rng.randrange(2) for row in rows for v in row}
        x[1] = 0
        broken = defects(rows, x)
        y = transfer(x)
        assert y[1] == 1 and all(supports[j] & broken for j in defects(rows, y))
    return max(costs)


def lists():
    nonzero = 0
    for n in range(3, 9):
        for seed in (8, 63):
            rng.seed(seed)
            formula, _ = instance(n)
            g = wildcard.gain(formula)
            p = wildcard.rate(g)
            assert (1-p)**3*(1-g) <= 40*p < (1-p)**3
            words = wildcard.construct(formula, 11, check=True)
            nonzero += int(verify(formula, 11, words) > 0)
    assert nonzero > 0
    print(f"12 promised lists including {nonzero} of positive width, 264 probes and 240 other inputs.")

    # Compare the choice against an exact average over all wildcard subsets.
    formula = [(1,2,3), (2,3,4), (-1,3,4), (1,2,-4)]
    p = wildcard.rate(wildcard.gain(formula))
    for bits in product((0,1), repeat=4):
        x = dict(enumerate(bits, 1))
        for weights in ([100,70,50,80,1,1,1,1], [1,1,1,1,10,20,30,40]):
            def loss(y):
                return (sum(w for c,w in zip(formula,weights) if wl.fails(c,y))
                        + 5*sum(weights[v+3] for v in y if y[v] == "*"))
            avg = Q(0)
            for flags in product((0,1), repeat=4):
                z = {v: "*" if flags[v-1] else x[v] for v in x}
                avg += loss(z)*p**sum(flags)*(1-p)**(4-sum(flags))
            assert loss(wildcard.mask(formula, x, p, weights)) <= avg
    cube = list(product((1,-1), (2,-2), (3,-3)))
    words = wildcard.construct(cube, 43)
    assert verify(cube, 43, words) >= 2
    assert verify(cube, 43, [{1: "*", 2: 1, 3: 0}]*86) == 86
    print("32 exact masking comparisons and two off-promise lists checked.")


def separation():
    rng.seed(63)
    formula, witness = instance(5)
    depths = []
    for k in (3,17,65,257):
        inst = anchored.compile_formula(formula, k=k)
        m, s = inst["m"], inst["s"]
        rows, depth, lift, g = wildcard.separate(inst)
        assert len(rows) <= 25*(s+k+2)
        assert max(Counter(abs(l) for r in rows for l in r).values()) <= 3
        D = max(depth[abs(l)] for row in inst["rows"][:s] for l in row)
        assert D <= 1+(3*s+1).bit_length()
        depths.append(D)
        rr, root, labels = cubic(rows)
        assert len(rr) <= 21*len(rows)
        assert set(Counter(i for r in rr for i in r).values()) == {3}
        ports = [(abs(labels[i]), int(labels[i] < 0)) for i in range(len(labels))]
        binary = [(j,*r) for j,r in enumerate(rr) if len(r) == 2]
        triples = [(j,*r) for j,r in enumerate(rr) if len(r) == 3]
        assert len(binary)+len(triples) == len(rr)

        def physical(x):
            z = [x[v] ^ sign for v, sign in ports]
            assert z[root[m]] == x[m]
            assert all(z[a]+z[b] == 1 for _,a,b in binary)
            return {j for j,a,b,c in triples if z[a]+z[b]+z[c] != 1}

        seen = set()
        for i in range(k):
            x = lift(anchored.probe(inst, i))
            assert x[m] == 0 and defects(rows,x) == {s+i}
            failed = physical(x)
            assert len(failed) == 3 and not seen & failed
            seen |= failed
        table, _ = anchored.realize(inst, [witness]*k)
        y = lift(table[0])
        assert y[m] == 1 and not defects(rows,y) and not physical(y)
        print(f"K={k:3}, module depth {D}, guard depth {depth[g]:2}, "
              f"{len(rows):5} logical and {len(rr):6} physical rows, {k} disjoint triples.")
    assert len(set(depths)) == 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test_fourier()
    spine()
    lists()
    separation()
