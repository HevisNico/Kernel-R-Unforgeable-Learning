"""Finite tests for repeated tables, closure, peeling and common losses."""
from collections import Counter
from itertools import product
from random import Random

from check_exceptional_addresses import mul, rank


def hash_checks():
    def horner(coeffs, x):
        v = 0
        for c in reversed(coeffs):
            v = mul(v, x) ^ c
        return v

    cases = 0
    for coeffs in product(range(8), repeat=4):
        for x in range(8):
            low, high = (horner(c, x) for c in (coeffs[:2], coeffs[2:]))
            assert low ^ mul(high, mul(x, x)) == horner(coeffs, x)
            cases += 1
    # Retain two bits per field evaluation. The four offsets may be correlated.
    seen = Counter(tuple((horner(cs, x) & 3) ^ (x & 1) for x in range(4))
                   for cs in product(range(8), repeat=4))
    assert len(seen) == 256 and set(seen.values()) == {16}
    print("Blocked Horner", cases, "offset vectors", len(seen))

    # Two repetitions and two slots, each with a four-symbol address.
    # Check all singleton lists and all address vectors.
    vectors = list(product(range(4), repeat=4))
    for lists in vectors:
        count = sum((x[0] == lists[0] or x[1] == lists[1])
                    and (x[2] == lists[2] or x[3] == lists[3]) for x in vectors)
        assert count == 49 and 4*count <= len(vectors)
    print("Repeated list tests", len(vectors)**2)


def family(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def closures():
    # Row 0 has no private block in the full family. The last row has
    # a repeated block and a slot in the pin block, denoted by -1.
    rows = [tuple(range(9)), (0, 1, 2, *range(9, 15)), (3, 4, *range(15, 22)),
            (5, 6, *range(22, 29)), (7, 8, *range(29, 36)),
            (-1, 36, 36, *range(37, 43))]
    assert all(len(row) == 9 for row in rows)
    assert set(rows[0]) <= set().union(*map(set, rows[1:]))
    masks = range(1 << len(rows))
    occ = [Counter(b for i in family(a) for b in rows[i] if b >= 0) for a in masks]
    blocks = [set(h) for h in occ]
    assert all(len(blocks[a]) > 6*a.bit_count() for a in masks if a)
    close = []
    for a in masks:
        scores = [6*j.bit_count() - len(blocks[j] - blocks[a]) for j in masks]
        best = max(scores)
        largest = 0
        for j in masks:
            if scores[j] == best:
                largest |= j
        assert scores[largest] == best and a & ~largest == 0
        close.append(largest)
    assert close[0] == 0 and close[1] != 1
    for a, b in product(masks, repeat=2):
        c = close[a]
        if blocks[b] <= blocks[c]:
            assert not close[b] & ~c
        if b and not b & c:
            assert len(blocks[b] - blocks[c]) > 6*b.bit_count()
    print("Closure pairs", len(masks)**2, "distinct closures", len(set(close)))

    # Solve every residual family backwards in a binary product model.
    # A permutation of a two-letter block is controlled by one bit.
    solved = 0
    for j in masks:
        order, active = [], j
        while active:
            i, b = next((i, b) for i in family(active) for b in rows[i]
                        if b >= 0 and occ[active][b] == 1)
            order.append((i, b))
            active ^= 1 << i
        for bits in product(range(2), repeat=j.bit_count()):
            target = dict(zip(family(j), bits))
            z = {-1: 0}
            for i, b in reversed(order):
                assert b not in z
                z[b] = target[i] ^ (sum(z.setdefault(t, 0) for t in rows[i] if t != b) % 2)
            assert all(sum(z[t] for t in rows[i]) % 2 == target[i] for i in target)
            solved += 1
    print("Reverse assignments", solved)

    rng = Random(613)
    cases = ties = eliminated = 0
    for _ in range(1500):
        pool = rng.sample(list(masks), rng.randint(2, 27))
        maxima = {close[a] for a in pool if not any(close[a] & ~close[b] == 0
                                                   and close[a] != close[b] for b in pool)}
        for c in sorted(maxima):
            left = [a for a in pool if close[a] == c]
            ties += int(len(left) > 1)
            selected, private = 0, {}
            while close[selected] != c:
                old = close[selected]
                j = 0
                for a in left:
                    j |= a
                j &= ~old
                options = {i: [b for b in rows[i] if b >= 0 and occ[j][b] == 1
                               and b not in blocks[old]] for i in family(j)}
                i = rng.choice([i for i in options if len(options[i]) >= 3])
                private[i] = set(rng.sample(options[i], 3))
                selected |= 1 << i
                left = [a for a in left if a >> i & 1]
                assert left and close[selected] != old and not close[selected] & ~c
            chosen = set().union(*private.values())
            assert len(chosen) == 3*selected.bit_count()
            for a in pool:
                if a not in left:
                    assert not chosen <= blocks[a]
                    eliminated += 1
                else:
                    assert not blocks[a & ~selected] & chosen
                    for i in private:
                        assert set(rows[i]) & chosen == private[i]
            cases += 1
    assert ties and eliminated
    print("Maximal classes", cases, "ties", ties, "excluded supports", eliminated)


def rank_three():
    # Compute the span of triple differences with nontrivial interleaved factors.
    from itertools import permutations
    group = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    index = {x: i for i, x in enumerate(group)}
    tab = [[index[tuple(x[i] for i in y)] for y in group] for x in group]
    rng = Random(831)
    vectors = []
    for _ in range(512):
        a, b, c = [rng.randrange(1, 60) for _ in range(3)]
        v = 0
        for x, y, z in product((0, a), (0, b), (0, c)):
            out = tab[tab[tab[tab[x][7]][y]][13]][z]
            v ^= 1 << out
        assert v.bit_count() % 2 == 0
        vectors.append(v >> 1)
    assert rank(vectors) == 59
    print("Translated triple differences", len(vectors), "rank", rank(vectors))


def common_miss():
    # All families of losses on four points. Include the empty loss.
    total = 0
    for subset in range(1 << 15):
        losses = [0] + [i+1 for i in family(subset)]
        best = max((x | y).bit_count() for x, y in product(losses, repeat=2))
        common = all(any((x | y) >> i & 1 == 0 for i in range(4))
                     for x, y in product(losses, repeat=2))
        assert common == (best < 4)
        if not common:
            assert max(x.bit_count() for x in losses) >= 2
        total += 1
    print("Two-loss families", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    hash_checks()
    closures()
    rank_three()
    common_miss()
