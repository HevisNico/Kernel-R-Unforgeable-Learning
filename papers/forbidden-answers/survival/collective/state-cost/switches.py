"""Small checks for 'Can one circuit handle every order?'

Use Python 3.10+ and run python3 -B switches.py. Assertions are required.
The finite examples test identities, not asymptotic circuit lower bounds.
"""
from collections import Counter
from itertools import combinations, permutations, product
from functools import reduce
from operator import xor
from random import Random


def label(f, order):
    return reduce(xor, (f[i][j] for i, j in enumerate(order)), 0)


def reserve(f):
    n = len(f)
    slots = set(range(n))
    addresses = set(range(n))
    span = {0}
    pairs = []
    while True:
        candidates = product(combinations(sorted(slots), 2),
                             combinations(sorted(addresses), 2))
        for (i, k), (a, b) in candidates:
            delta = f[i][a] ^ f[i][b] ^ f[k][a] ^ f[k][b]
            if delta not in span:
                span |= {x ^ delta for x in span}
                pairs.append((i, k, a, b))
                slots.difference_update((i, k))
                addresses.difference_update((a, b))
                break
        else:
            assert len(span) == 1 << len(pairs)
            return sorted(slots), sorted(addresses), pairs


def check_exchanges():
    cases = histograms = orientations = 0
    for bits in range(512):
        # Subtracting row and column constants from a binary table adds
        # only a fixed constant to the sum on a permutation.
        f = [[int(i*j != 0 and bits >> ((i-1)*3+j-1) & 1)
              for j in range(4)] for i in range(4)]
        slots, addresses, pairs = reserve(f)
        baseline = None
        for perm in permutations(addresses):
            hist = Counter()
            for switches in product(range(2), repeat=len(pairs)):
                order = dict(zip(slots, perm))
                for (i, k, a, b), swap in zip(pairs, switches):
                    order[i], order[k] = (b, a) if swap else (a, b)
                row = [order[i] for i in range(4)]
                assert sorted(row) == list(range(4))
                hist[label(f, row)] += 1
                orientations += 1
            if baseline is None:
                baseline = hist
            assert hist == baseline
            histograms += 1
        cases += 1
    print(f"Exchanges: {cases} normalized tables, {histograms} histograms,"
          f" {orientations} orientations")


def masks_and_groups():
    # The same two-bit alphabet under bitwise XOR and addition mod 4.
    rng = Random(2315)
    counts = []
    for add, minus in ((xor, xor), (lambda x, y: (x+y) % 4, lambda x, y: (x-y) % 4)):
        cases = 0
        for _ in range(8):
            f = {(i, j, x): rng.randrange(4)
                 for i, j, x in product(range(8), range(8), range(2))}
            slots = set(range(8))
            addresses = set(range(8))
            reserved = []
            parents = {0: None}
            while True:
                choices = product(combinations(sorted(slots), 2),
                                  combinations(sorted(addresses), 2),
                                  product(range(2), repeat=2))
                for (i, k), (j, l), (x, y) in choices:
                    diff = minus(add(f[i, l, y], f[k, j, x]),
                                 add(f[i, j, x], f[k, l, y]))
                    new = {add(s, diff): (s, len(reserved)) for s in parents
                           if add(s, diff) not in parents}
                    if new:
                        parents.update(new)
                        reserved.append((i, k, (j, x), (l, y)))
                        slots.difference_update((i, k))
                        addresses.difference_update((j, l))
                        break
                else:
                    break
            subgroup = [h for h in range(4)
                        if {add(s, h) for s in parents} == set(parents)]
            oriented = []
            for h in subgroup:
                switches = set()
                node = h
                while node != 0:
                    node, edge = parents[node]
                    assert edge not in switches
                    switches.add(edge)
                rows = {}
                for p, (i, k, u, v) in enumerate(reserved):
                    rows[i], rows[k] = (v, u) if p in switches else (u, v)
                oriented.append(rows)
            assert len(reserved) <= 3 and len(oriented) % 3 != 0
            for values in product(range(2), repeat=len(slots)):
                free = dict(zip(sorted(addresses), values))
                base = None
                for perm in permutations(sorted(addresses)):
                    hist = Counter()
                    for fixed in oriented:
                        rows = fixed | {i: (j, free[j])
                                        for i, j in zip(sorted(slots), perm)}
                        value = reduce(add, (f[i, j, x] for i, (j, x) in rows.items()), 0)
                        hist[min(value, 2)] += 1
                    if base is None:
                        base = hist
                    assert base == hist
                    cases += 1
        counts.append(cases)
    print(f"Mask-dependent exchanges: {counts[0]} XOR cases, {counts[1]} mod-four cases")


def valid(js, xs, ys):
    return sorted(zip(js, xs)) == list(enumerate(ys))


def code(records):
    # The first four addresses implement two reserved pairs. The
    # last four form two linked groups, all in the same bin.
    order = [a for a, _ in records]
    table = [0]*8
    for a, word in records:
        table[a] |= word
    raw = (int(order[0] == 1) ^ int(order[4] == 6)
           ^ ((int(order[2] == 3) ^ int(order[5] == 7)) << 1))
    return tuple(table), min(raw, 2)


def records(pairs, js, xs, locations, linked):
    rows = []
    for a, bit in enumerate(pairs):
        rows += [(2*a+bit, 0), (2*a+1-bit, 0)]
    for j, x, (u, v) in zip(js, xs, locations):
        # Two role bits followed by a one-bit tag and a two-bit link.
        # Masks are wider here than in the asymptotic list model.
        rows += [(4+u, 16 | j << 2 | (v if linked else 0)),
                 (4+v, 24 | x << 2)]
    return rows


def triple_check():
    switches = list(product(range(2), repeat=2))
    home = ((0, 1), (2, 3))

    def triples(js, xs, ys, linked):
        ref = [code(records(bits, (0, 1), ys, home, linked)) for bits in switches]
        assert sorted(Counter(ref).values()) == [1, 1, 2]
        assert sum(u == v for u, v in product(ref, repeat=2)) % 3 == 0
        total = 0
        for guess in product(product(range(4), repeat=2), repeat=2):
            for bits in switches:
                msg = code(records(bits, js, xs, guess, linked))
                total += sum(msg == u == v for u, v in product(ref, repeat=2))
        return (total * pow(len(switches), -1, 3)) % 3

    cases = accepted = 0
    for js, xs, ys in product(product(range(2), repeat=2), repeat=3):
        value = triples(js, xs, ys, True)
        assert value == int(valid(js, xs, ys))
        cases += 1
        accepted += value
    bad = ((0, 1), (1, 0), (0, 1))
    assert not valid(*bad) and triples(*bad, False) == 1
    assert (cases, accepted) == (64, 8)
    print(f"Three copies: {cases} inputs, {accepted} true,"
          " two copies cancel, removing links accepts a false instance")


def second_moments():
    signs = [sum(1 << x for x in range(16) if (x & row).bit_count() % 2)
             for row in range(16)]
    for subset in range(1, 1 << 16):
        n = subset.bit_count()
        sums = [n - 2*(subset & mask).bit_count() for mask in signs]
        assert sum(z*z for z in sums) == 16*n
        assert n*sum(2*abs(z) > n for z in sums) <= 4*16
    print("Random parity: 65535 nonempty four-bit sets, all second moments exact")


def binary_rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            col = x.bit_length()-1
            if col not in pivots:
                pivots[col] = x
                break
            x ^= pivots[col]
    return len(pivots)


def small_code():
    # Two independent blocks u and u XOR v, each of length six.
    # Radius one, eight labels. The six nonzero three-bit vectors
    # 1,...,6 define a linear code of dimension three and distance three.
    generators = [sum(((j >> bit) & 1) << (j-1) for j in range(1, 7))
                  for bit in range(3)]
    kernel = [reduce(xor, (g for g, b in zip(generators, z) if b), 0)
              for z in product(range(2), repeat=3)]
    assert len(set(kernel)) == 8
    assert min(x.bit_count() for x in kernel if x) == 3
    # Linear projection with kernel generated by these three words.
    masks = [z for z in range(64)
             if all((z & g).bit_count() % 2 == 0 for g in generators)]
    basis = []
    for z in masks:
        if binary_rank(basis+[z]) > len(basis):
            basis.append(z)
    assert len(basis) == 3

    def quotient(x):
        return sum(((z & x).bit_count() & 1) << i for i, z in enumerate(basis))

    assert {x for x in range(64) if quotient(x) == 0} == set(kernel)
    messages = {}
    exceptional = []
    support = []
    for x in range(4096):
        u, v = x >> 6, x & 63
        blocks = (u, u ^ v)
        active = min(block.bit_count() for block in blocks) <= 1
        if active:
            exceptional.append(x)
        if all((block & 3) == 3 for block in blocks):
            assert not active
            support.append(x)
        local = set()
        for z in range(8):
            j = z >> 2
            if blocks[j].bit_count() > 1:
                out = x
            else:
                out = 1 << 12 | z << 9 | quotient(u) << 6 | v
                projection = (out >> 6) & 7
                offset = (out & 63) if out >> 11 & 1 else 0
                low = [a for a in range(64) if a.bit_count() <= 1
                       and quotient(a) == (projection ^ quotient(offset))]
                assert low == [blocks[j]]
                assert (low[0] ^ offset) == u
            assert out < 8192 and messages.setdefault(out, x) == x
            local.add(out)
        assert (len(local) >= 4) == active
    assert len(exceptional) == 4096-57**2
    assert len(support) == 256
    monomials = [m for m in range(4096) if m.bit_count() < 4]
    rows = (sum(1 << i for i, m in enumerate(monomials) if m & x == m)
            for x in exceptional)
    rank = binary_rank(rows)
    assert rank == len(monomials) == 299
    print(f"Two blocks: {len(exceptional)} exceptional tables,"
          f" {len(messages)}/8192 messages, degree <4 rank {rank},"
          f" degree 4 witness size {len(support)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_exchanges()
    masks_and_groups()
    triple_check()
    second_moments()
    small_code()
