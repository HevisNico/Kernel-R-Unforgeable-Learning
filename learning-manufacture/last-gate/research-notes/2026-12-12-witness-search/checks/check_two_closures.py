"""Finite checks for XORs of conjunctions with arbitrary overlap.

Python 3.10+ and the standard library. Run with assertions enabled.
"""
from functools import reduce
from itertools import permutations, product
from operator import or_
from random import Random


def rank(vectors):
    basis = {}
    for value in vectors:
        while value:
            i = value.bit_length() - 1
            if i not in basis:
                basis[i] = value
                break
            value ^= basis[i]
    return len(basis)


def triples():
    def even(g):
        return sum(g[i] > g[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0
    G = [g for g in permutations(range(5)) if even(g)]
    index = {x: j for j, x in enumerate(G)}
    mul = [[index[tuple(g[k] for k in h)] for h in G] for g in G]
    assert len(G) == 60

    def right(vector, g):
        ans = 0
        while vector:
            bit = vector & -vector
            ans ^= 1 << mul[bit.bit_length()-1][g]
            vector ^= bit
        return ans

    one = [1 ^ (1 << i) for i in range(1, 60)]
    two = [x ^ right(x, g) for x in one for g in range(1, 60)]
    three = (x ^ right(x, g) for x in two for g in range(1, 60))
    assert rank(one) == rank(two) == rank(three) == 59
    print("A5: 205379 ordered triple differences, ranks 59, 59, 59.")


def closures():
    # The five chain rows have 31 new cells beyond row 0. Together they
    # tie at slope 6.2, while all five are excluded at slope 6.
    rows = [set(range(9))]
    cell = 13
    for i in range(5):
        row = {0, 1}
        if i:
            row.add(8+i)
        if i < 4:
            row.add(9+i)
        row.update(range(cell, cell + 9 - len(row)))
        cell = max(row) + 1
        rows.append(row)
    rows += [{0, 2, 4, *range(40, 46)}, set(range(46, 55))]
    assert all(len(row) == 9 for row in rows)
    subsets = range(1 << len(rows))
    touched = [set().union(*(row for i, row in enumerate(rows) if mask >> i & 1))
               for mask in subsets]
    assert all(5 * len(touched[j]) > 32 * j.bit_count() for j in subsets if j)

    def close(a, slope):
        score = [slope*j.bit_count() - 5*len(touched[j] - touched[a])
                 for j in subsets]
        best = max(score)
        ans = reduce(or_, (j for j in subsets if score[j] == best))
        assert score[ans] == best and (a & ~ans) == 0
        return ans

    lo = [close(a, 30) for a in subsets]
    hi = [close(a, 31) for a in subsets]
    assert any(lo[j] != hi[j] for j in subsets)
    for j in subsets:
        for i, row in enumerate(rows):
            if len(row & touched[lo[j]]) >= 3:
                assert lo[j] >> i & 1
        for f in subsets:
            diff = (lo[j | f] & ~hi[j]).bit_count()
            assert diff <= 45*f.bit_count()
            if touched[f] <= touched[lo[j]]:
                assert lo[f] & ~lo[j] == 0

    # Select a family in each closure class. No row support meeting all
    # reserved cells may avoid the selected closure.
    trials = 0
    rng = Random(1073)
    for K in sorted(set(lo)):
        family = [j for j in subsets if lo[j] == K]
        for _ in range(12):
            live = rng.sample(family, rng.randrange(1, len(family)+1))
            selected = 0
            reserved = set()
            while lo[selected] != K:
                fringe = reduce(or_, live) & ~lo[selected]
                choices = []
                for i, row in enumerate(rows):
                    if fringe >> i & 1:
                        free = row - touched[lo[selected]] - touched[fringe ^ (1 << i)]
                        if len(free) >= 3:
                            choices.append((i, free))
                i, free = rng.choice(choices)
                reserved.update(rng.sample(sorted(free), 3))
                selected |= 1 << i
                live = [j for j in live if j >> i & 1]
            assert all((K & ~lo[j]) == 0 for j in subsets if reserved <= touched[j])
            assert all(not (touched[j & ~selected] & reserved) for j in live)
            trials += 1
    print(f"Closures: 65536 comparisons, {sum(x!=y for x,y in zip(lo,hi))} slope changes,"
          f" {trials} private selection trials.")


def mobius(values, n):
    out = list(values)
    for i in range(n):
        for x in range(1 << n):
            if x >> i & 1:
                out[x] ^= out[x ^ (1 << i)]
    return out


def anchors():
    # A Boolean anchor is moved to zero. A term with rows in 'bad' rejects
    # their zero values and all its remaining tests reject their one values.
    rng = Random(100983)
    n = 8
    masks = range(1 << n)
    terms = {}
    for states in product((0, 1, 2), repeat=n):
        rows = sum(1 << i for i, x in enumerate(states) if x)
        bad = sum(1 << i for i, x in enumerate(states) if x == 2)
        terms[rows, bad] = [int(x & rows == bad) for x in masks]
        coeff = mobius(terms[rows, bad], n)
        assert all(coeff[m] == int(bad & ~m == 0 and m & ~rows == 0) for m in masks)
    keys = list(terms)
    active = 0
    for _ in range(300):
        picked = rng.sample(keys, 36)
        values = [sum(terms[t][x] for t in picked) % 2 for x in masks]
        F, H = rng.randrange(1 << n), rng.randrange(1 << n)
        H |= F
        coeff = mobius(values, n)
        fixed = [values[x & ~F] for x in masks]
        cf = mobius(fixed, n)
        assert cf == [c if not m & F else 0 for m, c in enumerate(coeff)]
        low = [c if (m & ~H).bit_count() <= 1 else 0 for m, c in enumerate(cf)]
        low_values = mobius(low, n)
        masked = [v if not x & F else 0 for x, v in enumerate(low_values)]
        extended = mobius(masked, n)
        assert all(extended[m] == low[m & ~F] for m in masks)
        for x in masks:
            if x & F or values[x] == low_values[x]:
                continue
            active += 1
            candidates = [m for m in masks if cf[m] and not low[m] and not m & ~x]
            assert candidates
            for m in candidates:
                assert any(not (bad & ~m) and not (m & ~rows)
                           and not (bad & ~x) for rows, bad in picked)
    assert active
    print(f"Anchors: 6561 conjunctions, 300 masks, {active} active disagreements.")


def shrinkage():
    # A small abstract instance with nested requirements and incomparable
    # candidates. These are row sets, independent of the group calculation.
    tokens = {}
    def block(key):
        if key not in tokens:
            start = 6*len(tokens)
            tokens[key] = set(range(start, start+6))
        return tokens[key]

    family = []
    for path in product(range(8), repeat=3):
        family.append(set().union(*(block(path[:i]) for i in range(4))))
    pool = family
    required = set()
    sizes = [len(pool)]
    for depth in range(1, 4):
        heavy = {row for row in set.union(*pool)
                 if 4*sum(row in term for term in pool) >= len(pool)}
        light = block((0,)*depth)
        assert light.isdisjoint(heavy)
        required |= light
        new = [term for term in family if len(required-term) <= 1]
        assert all(term in pool for term in new)
        assert len(new)*(len(light)-1) <= len(light)*len(pool)//4
        pool = new
        sizes.append(len(pool))
    assert sizes == [512, 64, 8, 1]
    print("List sizes:", *sizes)
    for r in range(1, 9):
        basis = [1 << (x ^ ((1 << r)-1)) for x in range(1 << r)]
        assert rank(basis) == 1 << r
    print("Product of sums: full ranks 2 through 256 at powers of two.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    triples()
    closures()
    anchors()
    shrinkage()

