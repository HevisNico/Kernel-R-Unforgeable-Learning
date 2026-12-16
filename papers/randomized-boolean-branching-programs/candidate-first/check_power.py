"""Finite checks for power.tex (Python 3.10+ with assertions).

The small codes and seed maps test linear algebra, conditioning and counts.
They do not instantiate the asymptotic extractors or prove the theorems.
"""
from collections import Counter
from itertools import product
from math import comb

from check_rank import dot, ev, on, rank
from check_shrinking import ceil_log


def groups():
    # Three disjoint groups of two basis rows, in six free positions.
    # Enumerate both rows of the restricted syndrome, including repeats.
    tests = failures = tight = 0
    for H in product(range(64), repeat=2):
        bad = 0
        K = [x for x in range(64) if ev(H, x) == 0]
        for j in range(3):
            T = (1 << (2*j), 2 << (2*j))
            defect = 2 - on(T, K)
            assert defect == rank(H) + 2 - rank(H + T)
            bad += int(defect > 0)
            failures += int(defect > 0)
            tests += 1
        assert bad <= rank(H)
        tight += int(bad == rank(H))
    print(f"Header groups: {tests} tests, {failures} failures, {tight} tight syndromes")


def columns():
    # Four columns of three rows each. Each of the two component
    # words has even parity, correcting any one missing column.
    tests = passing = tight = 0
    for G in product(range(4), repeat=3):
        if rank(G) < 2:
            continue
        encoded = []
        for j in range(6):
            u = [(1 << j) >> (2*i) & 3 for i in range(3)]
            u.append(u[0] ^ u[1] ^ u[2])
            encoded.append(sum(ev(G, a) << (3*e) for e, a in enumerate(u)))
        assert rank(encoded) == 6
        failed = [rank(G[i] for i in range(3) if S >> i & 1) != 2
                  for S in range(8)]
        for J in range(1 << 12):
            num = sum(failed[(J >> (3*i)) & 7] for i in range(4))
            tests += 1
            if num <= 1:
                assert rank(row & J for row in encoded) == 6
                passing += 1
            elif num == 2 and rank(row & J for row in encoded) < 6:
                tight += 1
    assert tight > 0
    print(f"Column code: {tests} tests, {passing} passes, {tight} two-failure obstructions")


def leaf_counts():
    # Coordinate 0 is the prefix, two more coordinates are read
    # adaptively. Bits 4,5 choose T, bit 6 chooses the slot.
    # The header changes the answer shift W. V flips the last bit.
    T = (4, 8, 12, 14)
    def label(x):
        return (x >> 4) & 3

    def header(x):
        return dot(x, T[label(x)])

    def shift(i, t):
        p = (8, 4, 12, 6)[i]
        assert not dot(p, T[i])
        return 1 ^ (p if t else 0) ^ ((i & t) << 7)

    def prelim(x):
        i, t = label(x), header(x)
        return t, (x >> 7) ^ (x & i & t)

    all_tests = mixed = translated = 0
    for left, right in product((2, 3), repeat=2):
        def leaf(x):
            b = (x >> 1) & 1
            return 2*b + ((x >> (right if b else left)) & 1)

        good = {(i, u): bool(T[i] & ~(3 | 1 << (right if u >= 2 else left)))
                for i in range(4) for u in range(4)}
        for a, t, y in product(range(2), repeat=3):
            hist = Counter()
            for x in range(256):
                i = label(x)
                if x & 1 != a or prelim(x) != (t, y):
                    continue
                z = x ^ (a * shift(i, t)) ^ (y << 7)
                assert (z & 1, label(z), prelim(z)) == (0, i, (t, 0))
                assert ((z ^ x) & 0x70) == 0
                translated += 1
                if good[i, leaf(x)]:
                    hist[i, leaf(x), (x >> 6) & 1] += 1
            for accept, slots in product(range(16), range(4)):
                leaves = [u for u in range(4) if accept >> u & 1]
                nums = [sum(good[i, u] for u in leaves) for i in range(4)]
                assert sum(nums) >= 3*len(leaves)
                for i, count in enumerate(nums):
                    got = sum(hist[i, u, s] for u in leaves for s in range(2)
                              if slots >> s & 1)
                    # A leaf has five free bits. Three specify label
                    # and slot, two specify the preliminary output.
                    assert got == count * slots.bit_count()
                    mixed += int(0 < count < len(leaves))
                    all_tests += 1
    assert mixed > 0
    print(f"Leaf counts: {all_tests} tests, {mixed} mixed, {translated} translations")


def rounds():
    # Largest initial budget with a schedule that misses every cut.
    # Compare the closed recurrence with an exhaustive search over
    # nondecreasing budgets going backwards from zero.
    tests = certified = 0
    for n in list(range(4, 65)) + [100, 256, 512, 1024, 2048]:
        k, d = n//2, n - n//2
        lengths = [ceil_log(comb(k+r, r)) for r in range(d+1)]
        for v in range(1, n.bit_length()):
            G = (n + (1 << v) - 1) >> v
            assert all(b <= (v+2)*(r+G) for r, b in enumerate(lengths))
            reach = {0}
            m = 0
            for q in range(1, 7):
                if n <= 64:
                    reach = {a for r in reach for a in range(r, d+1)
                             if (1 << a) < (comb(k+r, r) << G)}
                m = min(d, G + lengths[m] - 1)
                if n <= 64:
                    assert reach == set(range(m+1))
                assert m + G < (v+4)**q * G
                if (v+4)**q * G <= d + G:
                    assert m < d
                    certified += 1
                tests += 1
    assert certified
    print(f"Round cuts: {tests} recurrences, {certified} sufficient budgets")


def budgets():
    tests = empty = 0
    for n in range(4, 202):
        D = ceil_log(4*n)
        for k in range(n+1):
            b = ceil_log(comb(n, k))
            for v in range(1, D+1):
                scale = 1 << v
                s = max(0, b - n + (n + scale - 1)//scale)
                assert s <= (n + scale - 1)//scale
                if (2*k-n)**2 * scale >= 4*n*n and n >= 2*scale:
                    assert s == 0
                    empty += 1
                tests += 1
    print(f"Advice: {tests} budgets, {empty} forced zero by the gap bound")


if __name__ == "__main__":
    groups()
    columns()
    leaf_counts()
    rounds()
    budgets()
