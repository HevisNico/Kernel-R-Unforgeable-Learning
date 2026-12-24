"""Finite distributions in the Kernel R history note. Python 3.10+.

This is an exhaustive arithmetic check over a group of order five.
It contains no deployed cryptography and tests no hardness assumption.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

Q = 5
ANCHORS = (0, 2, 6, 8)
FREE = tuple(j for j in range(20) if j not in ANCHORS)


def rows():
    """Two groups of size two per linear class, two shared product classes."""
    for i in range(2):
        for t in range(20):
            yield (6*i + t % 2, 6*i + 2 + (t//2) % 2,
                   6*i + 4 + (t + t//10) % 2, 12 + (t+i) % 4,
                   16 + (t + t//4 + i) % 4)


def scatter(value, positions):
    return sum(((value >> j) & 1) << pos for j, pos in enumerate(positions))


def gather(value, positions):
    return sum(((value >> pos) & 1) << j for j, pos in enumerate(positions))


def translate_word(bits):
    mask = 0
    for i in range(2):
        a, b = (bits >> (2*i)) & 1, (bits >> (2*i + 1)) & 1
        mask ^= ((a*3) ^ (b*12) ^ ((a ^ b)*48)) << (6*i)
    return mask


def check_records():
    host = list(rows())
    assert len(set(host)) == 40
    assert all(len(set(row)) == 5 for row in host)
    assert Counter(j for row in host for j in row) == Counter({j: 10 for j in range(20)})
    # Tabulate the two parts of the row function using disjoint positions.
    lin = [sum((((x >> a) ^ (x >> b) ^ (x >> c)) & 1) << j
               for j, (a, b, c, u, v) in enumerate(host))
           for x in range(1 << 12)]
    prod = [sum((((x >> (u-12)) & (x >> (v-12))) & 1) << j
                for j, (a, b, c, u, v) in enumerate(host))
            for x in range(1 << 8)]

    # Enumerate original orders first. One hidden key bit uses anchor 0.
    # The other three anchors encode the field mask as a little-endian integer.
    shifts = [translate_word(i) for i in range(16)]
    assert all(gather(s, ANCHORS) == i for i, s in enumerate(shifts))
    normal_outputs = {}
    counts = {}
    admissible = 0
    for x in range(1 << 20):
        word = gather(x, ANCHORS)
        k, r = word % 2, word // 2
        if r >= Q:
            continue
        admissible += 1
        normal = x ^ shifts[word]
        assert gather(normal, ANCHORS) == 0
        y = lin[x & 4095] ^ prod[x >> 12]
        if normal not in normal_outputs:
            w = gather(normal, FREE)
            assert scatter(w, FREE) == normal
            v = sum((1 + i % 4) * ((w >> i) & 1) for i in range(len(FREE))) % Q
            normal_outputs[normal] = (y, v)
        y0, v = normal_outputs[normal]
        assert y == y0
        # The toy group is additive. All coefficients are public.
        commitment = (r + 2*k + v) % Q
        pair = (y, commitment)
        if pair not in counts:
            counts[pair] = [0, 0]
        counts[pair][k] += 1

    assert admissible == 655360 and len(normal_outputs) == 65536
    assert all(a == b and a > 0 for a, b in counts.values())
    assert len(counts) == 208640
    print(f"Legal order words: {admissible} of {1 << 20}")
    print(f"Normalised words: {len(normal_outputs)}")
    print(f"Terminal outputs: {len(set(y for y, v in normal_outputs.values()))}")
    print(f"Distinct output and commitment pairs: {len(counts)}")
    print("Every pair has identical counts for the two key values.")


def check_schedules():
    """Exhaust an independent ten-position host with a private schedule."""
    from itertools import permutations
    from math import factorial

    assert factorial(57) < (1 << 256) < (1 << 257) < factorial(58)

    # For each of ten distinct slot tuples also take its complement.
    host = []
    for i in range(10):
        row = (0,) + tuple(2*j + ((i >> (j-1)) & 1) for j in range(1, 5))
        host.extend([row, tuple(t ^ 1 for t in row)])
    assert len(set(host)) == 20
    assert all(len(set(row)) == 5 for row in host)
    assert Counter(j for row in host for j in row) == Counter({j: 10 for j in range(10)})

    def evaluate(x):
        return sum(((((x >> a) ^ (x >> b) ^ (x >> c)) ^
                     ((x >> u) & (x >> v))) & 1) << j
                   for j, (a, b, c, u, v) in enumerate(host))

    def rank(perm):
        available = list(range(len(perm)))
        result = 0
        for val in perm:
            result += available.index(val) * factorial(len(available)-1)
            available.remove(val)
        return result

    # Compare lexicographic unranking with independent enumeration.
    def unrank(index, size):
        assert 0 <= index < factorial(size)
        pool = list(range(size))
        out = []
        while pool:
            j, index = divmod(index, factorial(len(pool)-1))
            out.append(pool.pop(j))
        return tuple(out)

    for index in (0, 1, (1 << 256), (1 << 257)-1, factorial(58)-1):
        assert rank(unrank(index, 58)) == index
    schedules = list(permutations(range(3)))[:Q]
    assert all(unrank(i, 3) == p for i, p in enumerate(schedules))
    anchors = (0, 2)
    free = tuple(j for j in range(10) if j not in anchors)
    counts, strong, histories = {}, {}, set()
    for x in range(1 << 10):
        y = evaluate(x)
        for actual_r, prefix in enumerate(schedules):
            schedule = prefix + tuple(range(3, 10))
            history = tuple((i, ((x >> i) & 1) ^ second)
                            for i in schedule for second in (0, 1)) + ("E",)
            histories.add(history)
            first, second = history[:-1:2], history[1:-1:2]
            assert all(i == j and a ^ b == 1
                       for (i, a), (j, b) in zip(first, second))
            recovered = sum(v << i for i, v in first)
            order = tuple(i for i, v in first)
            r = rank(order[:3])
            assert order[3:] == tuple(range(3, 10))
            assert recovered == x and r == actual_r
            k = gather(recovered, anchors)
            normal = recovered ^ translate_word(k)
            assert evaluate(normal) == y
            w = gather(normal, free)
            assert scatter(w, free) ^ translate_word(k) == x
            commitment = (r + 2*k + sum((1+i % 4) * ((w >> i) & 1)
                                         for i in range(len(free)))) % Q
            for table, index in [(counts, (y, commitment)), (strong, (w, commitment))]:
                table.setdefault(index, [0]*4)[k] += 1
    assert len(histories) == (1 << 10) * Q
    assert len(strong) == (1 << 8) * Q
    assert all(row == [1, 1, 1, 1] for row in strong.values())
    assert all(min(row) > 0 and min(row) == max(row) for row in counts.values())
    print(f"Private schedules: {len(schedules)}")
    print(f"Legal scheduled histories: {len(histories)}")
    print(f"Scheduled normalised words: {len(strong)//Q}")
    print(f"Scheduled terminal outputs: {len(set(y for y, c in counts))}")
    print(f"Distinct scheduled output and commitment pairs: {len(counts)}")
    print("Every scheduled pair has identical counts for all four key values.")
    print("Exact rank and unrank checks for 3 and 58 blocks passed.")


def check_transcripts():
    # Project to a single binary fact w. For each fixed record and answer,
    # compare the full transcript histograms under every challenge rule.
    # The first message is a + 2*b because the fact mask is fixed to zero.
    field = range(Q)
    coins = tuple(product(field, repeat=2))
    total = 0
    for w in (0, 1):
        for record in field:
            for challenge in product(field, repeat=Q):
                views = []
                for k in (0, 1):
                    r = (record - 2*k - 3*w) % Q
                    hist = Counter()
                    for a, b in coins:
                        first = (a + 2*b) % Q
                        c = challenge[first]
                        z0, z1, z2 = (a + c*r) % Q, (b + c*k) % Q, (c*w) % Q
                        assert (z0 + 2*z1 + 3*z2) % Q == (first + c*record) % Q
                        assert z2 == c*w % Q
                        hist[first, c, z0, z1, z2] += 1
                    views.append(hist)
                assert views[0] == views[1]
                total += 1
    print(f"Challenge functions: {Q**Q}")
    print(f"Matching conditional transcript histograms: {total} pairs")
    print(f"Transcript samples enumerated: {total*2*len(coins)}")


def check_mask_bias():
    # Compare exact sampling to reducing three fair bits modulo five.
    exact = [Counter((r + 2*k) % Q for r in range(Q)) for k in range(2)]
    assert exact[0] == exact[1]
    biased = [Counter((r + 2*k) % Q for r in range(8)) for k in range(2)]
    dist = Fraction(sum(abs(biased[0][i]-biased[1][i]) for i in range(Q)), 16)
    assert dist == Fraction(1, 4)
    print(f"Conditional total variation under naive reduction modulo five: {dist}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check_records()
    check_schedules()
    check_transcripts()
    check_mask_bias()
