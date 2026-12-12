"""Finite checks for joint tests. Python 3.10+ and the standard library."""
from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import or_
from random import Random


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def anf(values):
    out = list(values)
    for i in range(len(values).bit_length()-1):
        for m in range(len(values)):
            if m >> i & 1:
                out[m] ^= out[m ^ (1 << i)]
    return [m for m, v in enumerate(out) if v]


def anchors():
    # A rejected joint test may have active raw monomials at a second
    # rejecting point. An anchor match on every coordinate prevents this.
    assert anf([0, 1, 1, 0]) == [1, 2]
    assert all(m & ~3 == 0 for m in (1, 2))
    count = 0
    for first, last in product(range(4), repeat=2):
        good = [i for i in range(16) if i & 3 != first and i >> 2 != last]
        assert len(good) == 9
        for word in range(1 << len(good)):
            table = sum(1 << good[i] for i in bits(word))
            for a in range(16):
                rejected = []
                if a & 3 == first:
                    rejected.append(3)
                if a >> 2 == last:
                    rejected.append(12)
                terms = anf([(table >> (a ^ u)) & 1 for u in range(16)])
                for edge in rejected:
                    assert all(m & edge for m in terms)
                    for x in range(16):
                        if (x ^ a) & edge == 0:
                            assert not any(m & ~(x ^ a) == 0 for m in terms)
                count += 1
    print("Guarded tables and anchors", count)

    # The coefficient of the outside bit may be a different guarded
    # function. Substitution of any set keeps exactly the disjoint terms.
    rng = Random(496)
    for _ in range(400):
        a = rng.randrange(32)
        values = [rng.randrange(2) if i & 3 and i & 12 else 0 for i in range(32)]
        table = [values[a ^ i] for i in range(32)]
        terms = anf(table)
        for f in range(32):
            assert anf([table[i & ~f] for i in range(32)]) == [
                m for m in terms if not m & f]
    print("Coefficient substitutions", 400*32)


def matchings(mask):
    if not mask:
        yield ()
        return
    x = mask & -mask
    yield from matchings(mask ^ x)
    for j in bits(mask ^ x):
        edge = x | (1 << j)
        for rest in matchings(mask ^ edge):
            yield (edge,) + rest


def neighborhoods():
    # Count exact misses under independent sampling with probability 1/2.
    # Each matching stands for the disjoint tests rejecting the anchor.
    full = 63
    ms = list(matchings(full))
    assert len(ms) == 76
    count = crossing = 0
    for edges in ms:
        for state in product(range(3), repeat=6):
            core = sum(1 << i for i in range(6) if state[i] == 2)
            high = sum(1 << i for i in range(6) if state[i])
            choices = [e for e in edges if e & high and not e & core]
            if not choices:
                continue
            ground = reduce(or_, choices)
            assert not ground & core
            assert ground.bit_count() <= 2*(high & ~core).bit_count()
            crossing += any(e & ~high for e in choices)
            missed = 0
            for f in range(64):
                if f & ~ground:
                    continue
                if all(e & ~f for e in choices):
                    missed += 1
            assert missed == 3**len(choices)
            for m in range(64):
                if all(e & m for e in edges):
                    assert len(edges) <= core.bit_count()+len(choices)+(m & ~high).bit_count()
            count += 1
    # Looking only for tests wholly inside H fails on three crossing pairs.
    edges = [9, 18, 36]
    assert all(e & 7 and e & ~7 for e in edges)
    assert 7 in anf([int(all((x & e).bit_count() == 1 for e in edges))
                     for x in range(64)])
    print("Neighborhood cases", count, "with crossings", crossing)


def closures():
    rows = [set(range(9)), {0, 1, 2, 3, 4, *range(9, 13)},
            {5, 6, 7, 8, *range(13, 18)}, {0, 1, 2, 3, *range(18, 23)},
            {0, 1, 2, *range(22, 28)}, {0, 1, 2, 3, *range(27, 32)}]
    assert all(len(r) == 9 for r in rows)
    subsets = range(64)
    cells = [set().union(*(rows[i] for i in bits(m))) for m in subsets]
    assert all(10*len(cells[m]) > 49*m.bit_count() for m in subsets if m)

    def close(a, slope):
        score = [slope*j.bit_count()-10*len(cells[j]-cells[a]) for j in subsets]
        best = max(score)
        union = reduce(or_, (j for j in subsets if score[j] == best))
        assert score[union] == best and not a & ~union
        return union

    lo = [close(a, 45) for a in subsets]
    hi = [close(a, 47) for a in subsets]
    assert lo[1] != hi[1]
    for a, extra in product(subsets, repeat=2):
        assert (lo[a | extra] & ~hi[a]).bit_count() <= 45*extra.bit_count()
        if cells[extra] <= cells[lo[a]]:
            assert not lo[extra] & ~lo[a]
    trials = unmarked = 0
    rng = Random(573)
    for k in sorted(set(lo)):
        family = [j for j in subsets if lo[j] == k]
        for trial in range(32):
            live = family[:] if not trial else rng.sample(family, rng.randint(1, len(family)))
            original = live[:]
            marked = 0
            while True:
                union = reduce(or_, live)
                freq = Counter(c for i in bits(union) for c in rows[i])
                private = {c for c, v in freq.items() if v == 1}
                choices = [i for i in bits(union & ~marked) if rows[i] & private]
                if not choices:
                    break
                row = 1 << rng.choice(choices)
                marked |= row
                live = [j for j in live if j & row]
            unmarked += bool(union & ~marked)
            assert all(marked & ~j == 0 for j in live)
            assert [j for j in original if private <= cells[j]] == live
            # This tests against ALL subsets, including larger closures.
            assert all(k & ~lo[j] == 0 for j in subsets if private <= cells[j])
            trials += 1
    assert unmarked
    print("Closure comparisons", 64**2, "filtered families", trials, "with unmarked rows", unmarked)


def fresh_partners():
    # Three inside rows. Each term pairs them in order with a triple of
    # outside rows. A chosen term must have fewer than two old partners.
    triples = [sum(1 << i for i in triple) for triple in combinations(range(5), 3)]
    budgets = [x for x in range(32) if x.bit_count() <= 2]
    qualified = selections = 0
    for family in range(1 << len(triples)):
        terms = [triples[i] for i in bits(family)]
        if any(all((m & x).bit_count() >= 2 for m in terms) for x in budgets):
            continue
        qualified += 1
        for first in terms:
            for x in budgets:
                if x.bit_count() != 2 or x & ~first:
                    continue
                choices = [m for m in terms if (m & x).bit_count() < 2]
                assert choices and first not in choices
                for second in choices:
                    y = sum(1 << i for i in list(bits(second & ~x))[:2])
                    assert not x & y and (x | y).bit_count() == 4
                    used = Counter(i for term, subset in ((first, x), (second, y))
                                   for i, j in enumerate(bits(term)) if subset >> j & 1)
                    assert max(used.values()) == 2
                    selections += 1
    print("Outside triples, qualifying families", qualified, "extensions", selections)


def products_and_majority():
    # A product may keep just the witnesses of the largest set of rows.
    ms = list(matchings(63))
    for a, b in product(ms, repeat=2):
        support = reduce(or_, a+b, 0)
        assert support.bit_count() <= 4*max(len(a), len(b))
    # Every partial assignment of at most floor(l/4) bits. A threshold
    # still has large degree, even allowing the fixed bits to be arbitrary.
    checked = 0
    for length in (3, 5, 7, 9, 11):
        for t in range(length//4+1):
            for ones in range(t+1):
                f = [int(2*(v.bit_count()+ones) > length) for v in range(1 << (length-t))]
                assert max(m.bit_count() for m in anf(f)) >= (length+1)//2-t
                checked += comb(length, t)*comb(t, ones)
    print("Matching products", len(ms)**2, "majority restrictions", checked)


if __name__ == "__main__":
    anchors()
    neighborhoods()
    closures()
    fresh_partners()
    products_and_majority()
