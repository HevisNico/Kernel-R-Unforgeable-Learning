"""Finite checks for the conjunction volume bound. Standard library, Python 3.12."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

from check_indicator_support import G
from check_parity_repair import e, h, h2, fold, mul


def packets():
    # The packet sizes are powers of two. At j=a the parity test must fail.
    count = 0
    for log_a in range(11):
        a = 1 << log_a
        for j in range(a+1):
            parity = comb(2*a-1-j, a-j) % 2
            assert parity == int(j == 0 or j == a)
            count += 1
    print("Packet parities including boundaries", count)


def small_tree():
    # Three letters, R=2, four stages and a=2. Check each hidden coordinate.
    leaves = 0
    for base in range(2):
        for frozen in (1, 2):
            def grow(z, pending, todo):
                if not todo:
                    yield z
                    return
                for packet in combinations(pending[:3], 2):
                    child = list(z)
                    for i in packet:
                        child[i] = todo[0]
                    yield from grow(child, [j for j in pending if j not in packet],
                                    todo[1:])

            table = Counter()
            letters = [g for g in range(3) if g != base for _ in range(2)]
            words = list(grow([base]*12, list(range(frozen, 12)), letters))
            assert len(words) == 81
            for z in words:
                assert all(z.count(g) == 4 for g in range(3))
                assert z[:frozen] == [base]*frozen
                table.update(enumerate(z))
            for j in range(12):
                for g in range(3):
                    assert table[j, g] % 2 == (g == base)
            leaves += len(words)
    print("Small parity trees, leaves", leaves)


def lifts(rng):
    paths = 0
    for r in (1, 2, 4, 8, 16, 32):
        m = 120*r
        for n in (m, m+1, 2*m-1):
            for frozen in sorted({1, max(r//2, 1), r}):
                for side, (base, pad) in enumerate(((e, h), (h, h2))):
                    z = [base]*m + [pad]*(n-m)
                    free = list(range(frozen, m))
                    for target in G:
                        if target == base:
                            continue
                        for _ in range(2):
                            a = 1 << rng.randrange(r.bit_length())
                            size = r//a
                            assert len(free) >= 2*r
                            rng.shuffle(free)
                            hit = set()
                            for j in rng.sample(range(2*a-1), a):
                                hit.update(free[size*j:size*(j+1)])
                            assert len(hit) == r
                            for j in hit:
                                z[j] = target
                            free = [j for j in free if j not in hit]
                    assert Counter(z[:m]) == {t: 2*r for t in G}
                    assert z[:frozen] == [base]*frozen and (z[0] == e) == (side == 0)
                    assert 120*z.count(e) >= n and 30*z.count(e) <= n
                    assert min(Counter(z).values())*54000 >= n
                    paths += 1
            u = [e]*m + [h]*(n-m)
            v = [mul(x, h) for x in u]
            for _ in range(100):
                row = rng.sample(range(n), 9)
                assert fold(u[j] for j in row) == fold(v[j] for j in row)
    print("Balanced paths with padding", paths)


def exposure(rng):
    # Reject just one letter. Enumerate the final newly exposed slot.
    checked = 0
    for r in (32, 64, 128, 256):
        for base in (e, h):
            stock = Counter({x: 2*r for x in G})
            stock[base] -= r
            for _ in range(r//2):
                stock[rng.choice(G)] -= 1
            for pos in range(9):
                fixed = rng.choices(G, k=9)
                mass = Counter()
                for x in G:
                    fixed[pos] = x
                    mass[fold(fixed)] += stock[x]
                for rejected in G:
                    assert 240*mass[rejected] >= stock.total()
                    checked += 1
    # The three-letter test passes on both reference words, no matter its width.
    assert all(fold(seq) in (e, h, h2)
               for k in range(10) for seq in ([e]*k + [h]*(9-k), [h]*k + [h2]*(9-k)))
    print("Dense predicates at the last exposure", checked)


def freeze(family, d, limit, reverse=False):
    used = 0
    order = []
    cost = sum(min(a.bit_count(), limit) for a in family if a.bit_count() > d)
    while True:
        candidates = [i for i, a in enumerate(family)
                      if d < (a & ~used).bit_count() <= limit]
        if not candidates:
            break
        j = candidates[-1] if reverse else candidates[0]
        used |= family[j]
        order.append(j)
    assert len(set(order)) == len(order)
    assert used.bit_count() <= cost
    assert all(not d < (a & ~used).bit_count() <= limit for a in family)
    return used, order


def freezing():
    # The second and third supports enter only after previous freezes.
    chain = [0b000011, 0b001111, 0b111111]
    assert freeze(chain, 1, 2) == (63, [0, 1, 2])
    count = different = 0
    for sets in combinations(range(1, 64), 3):
        for d, limit in ((1, 2), (1, 4), (2, 3), (3, 5)):
            first = freeze(sets, d, limit)[0]
            last = freeze(sets, d, limit, True)[0]
            different += (first != last)
            count += 1
    assert different > 0
    print("Freeze families and windows", count, "order-dependent", different)


def charging():
    # The cutoff dominates the list size and the conditional exposure loss.
    assert 2**20 > 2160*472
    pairs = 0
    for factor in (1, 2, 3, 9, 17, 100, 2**20*3, 2**20*17):
        for w in range(1, 4097):
            cost = sum(min(w, factor*(1 << j)) for j in range((w-1).bit_length()))
            assert cost <= ((factor-1).bit_length()+2)*w
            pairs += 1
    print("Dyadic charges", pairs)


def insert(pivots, x):
    while x:
        i = x.bit_length()-1
        if i not in pivots:
            pivots[i] = x
            return 1
        x ^= pivots[i]
    return 0


def rank_control():
    # The two sides agree at the omitted origin. The variables are x and b*x.
    count = 0
    for r in range(2, 10):
        mask = (1 << ((1 << r)-1))-1
        full = mask | (mask << ((1 << r)-1))
        mono = [sum(1 << (x-1) for x in range(1, 1 << r) if x & j == j)
                for j in range(1 << r)]
        y = [mono[1 << j] for j in range(r)]
        trace = []
        prefix = y[0]
        for j in range(1, r-1):
            prefix = full ^ ((full ^ prefix) & (full ^ y[j]))
            trace.append(prefix)
        assert prefix ^ y[-1] ^ (prefix & y[-1]) == mask
        for b in range(1, r):
            pivots = {}
            for j, v in enumerate(mono):
                if j.bit_count() <= b:
                    insert(pivots, v)
                    insert(pivots, v << ((1 << r)-1))
            k = sum(insert(pivots, v) for v in trace)
            assert k == r-1-b and (k+2)*b >= r
            count += 1
    print("Two-slice rank controls", count)


def sharing(rng):
    cases = 0
    for level in range(3, 10):
        width = 9*(1 << level)
        family = [511 << j for j in range(0, width, 9)]
        nodes = family[:]
        while len(nodes) > 1:
            nodes = [a | b for a, b in zip(nodes[::2], nodes[1::2])]
            family.extend(nodes)
        assert sum(a.bit_count() for a in family) == width*(level+1)
        assert len(family) == 2*(1 << level)-1
        for _ in range(30):
            fixed = sum(1 << j for j in rng.sample(range(width), width//4))
            sizes = [(a & ~fixed).bit_count() for a in family]
            for d in (9, width//4, width//2):
                assert any(d < w <= 2*d for w in sizes)
                cases += 1
    print("Shared tree windows", cases)


if __name__ == "__main__":
    random = Random(610012)
    packets()
    small_tree()
    lifts(random)
    exposure(random)
    freezing()
    charging()
    rank_control()
    sharing(random)
