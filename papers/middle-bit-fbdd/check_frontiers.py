"""Finite consistency checks for six-fifths.tex, using only the standard library."""
from collections import defaultdict
from itertools import combinations


def check_rectangles(n):
    k, t = 6 * n // 5, n // 5
    N = 1 << n
    tables = rows = comparisons = 0
    for b in range(t, k // 2 + 1):
        a = k - b
        M, L = 1 << (n - b), 1 << (n - a)
        groups = defaultdict(lambda: defaultdict(list))
        for A in range(1, 1 << a, 2):
            for B in range(1, 1 << b, 2):
                direct = bytearray()
                for X in range(L):
                    x = A + (X << a)
                    offset = (A * B >> b) + (B * X << (a - b))
                    for Y in range(M):
                        y = B + (Y << b)
                        bit = (x * y >> (n - 1)) & 1
                        assert bit == int((offset + A * Y) % M >= M // 2)
                        direct.append(bit)
                        tables += 1
                groups[bytes(direct)][A % M].append((A, B))
                rows += 1
        for slopes in groups.values():
            u = next(iter(slopes))
            assert set(slopes) <= {u, (-u) % M}
            for pairs in slopes.values():
                for (A, B), (C, D) in combinations(pairs, 2):
                    comparisons += 1
                    assert (B - D) % L == 0
                    assert ((A * B >> b) - (C * D >> b)) % M == 0
                    assert abs(A - C) < M << t and abs(B - D) < L << t
                    z = (A * B - C * D) % N
                    assert min(z, N - z) < 1 << b
    return tables, rows, comparisons


def check_witnesses(n):
    # Enumerate signed integer additions, even when they are not legal digit
    # changes. Compare the exact number of hits with the arc estimate.
    k, t = 6 * n // 5, n // 5
    N = 1 << n
    candidates = total = 0
    for b in range(t, k // 2 + 1):
        a = k - b
        # The differences are periodic in x modulo 2^a and y modulo 2^b.
        sample_size = 1 << (k - 2)
        for i in range(1 - (1 << t), 1 << t):
            for j in range(1 - (1 << t), 1 << t):
                if not (i or j):
                    continue
                dx, dy = i << (n - b), j << (n - a)
                hits = 0
                for x in range(1, 1 << a, 2):
                    for y in range(1, 1 << b, 2):
                        v = (x * dy + y * dx + dx * dy) % N
                        hits += min(v, N - v) < 1 << b
                assert hits * N <= 4 * (1 << b) * sample_size
                candidates += 1
                total += hits * (1 if a == b else 2)
    assert total <= 64 * (1 << (k - 2))
    return candidates, total


def check_cut(n):
    # Iterate through the subset lattice. A step that crosses from negative
    # to positive would skip the cut. The first and last signs force a hit.
    G = n // 5
    low = (1 << n) - 1
    def top_reads(x, y):
        run = min(2 * G, (y ^ (y + 1)).bit_length() - 1)
        return (x >> (n - run)).bit_count()

    def gap(mask):
        x, y = mask & low, mask >> n
        return mask.bit_count() - 6 * G - min(top_reads(x, y), top_reads(y, x))

    assert gap(0) < 0 < gap((1 << (2 * n)) - 1)
    edges = 0
    for mask in range(1 << (2 * n)):
        start = gap(mask)
        for j in range(2 * n):
            if mask & (1 << j) == 0:
                assert gap(mask | (1 << j)) <= start + 1
                edges += 1
    return edges


def check_near_rows(n):
    # Compare every pair of actual odd rows, without using the affine formula.
    N = 1 << n
    tested = close = shifted = 0
    for t in range(1, n // 5 + 1):
        for b in range(t, (n + t) // 2 + 1):
            a = n + t - b
            M, L = 1 << (n - b), 1 << (n - a)
            rows = []
            for A in range(1, 1 << a, 2):
                for B in range(1, 1 << b, 2):
                    row = bytes((((A + (X << a)) * (B + (Y << b))) >> (n - 1)) & 1
                                for X in range(L) for Y in range(M))
                    rows.append((A, B, int.from_bytes(row, "little")))
            for (A, B, row), (C, D, other) in combinations(rows, 2):
                tested += 1
                mismatches = (row ^ other).bit_count()
                if 8 * mismatches >= L * M:
                    continue
                close += 1
                assert C % M in (A % M, (-A) % M)
                if (C - A) % M == 0:
                    shifted += bool(mismatches)
                    assert (B - D) % L == 0
                    z = (A * B - C * D) % N
                    assert 2 * L * M * (min(z, N - z) - (1 << b)) < mismatches * N
    return tested, close, shifted


def check_rounding(n):
    # Use small initial precisions too, so that tests exercise actual errors.
    # Work in units of 1/N. The rounded accumulator never uses future bits.
    N = 1 << n
    trials = errors = 0
    for j0 in range((n + 1) // 2, n):
        for initial in range(1, n + 1):
            for x in range(N):
                for y in range(N):
                    low = (1 << j0) - 1
                    acc = (x & low) * (y & low) % N
                    acc = (acc >> (n - initial)) << (n - initial)
                    for j in range(j0, n):
                        mask = (N >> j) - 1
                        acc += (((x >> j) & 1) * (y & mask)
                                + ((y >> j) & 1) * (x & mask)) << j
                        lost = max(0, n - initial - (j + 1 - j0))
                        acc = (acc % N >> lost) << lost
                    discarded = (x * y - acc) % N
                    assert discarded * (1 << initial) < 2 * N
                    if (x * y % N >= N // 2) != (acc >= N // 2):
                        assert x * y % (N // 2) < discarded
                        errors += 1
                    trials += 1
    return trials, errors


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rect = [check_rectangles(n) for n in range(5, 12)]
    print("Rectangle entries, rows, equal-slope pairs", *map(sum, zip(*rect)))
    witnesses = [check_witnesses(n) for n in range(5, 12)]
    print("Signed changes and weighted hits", *map(sum, zip(*witnesses)))
    print("Critical cut transitions for m = 10", check_cut(10))
    near = [check_near_rows(n) for n in range(5, 11)]
    print("Row pairs, near pairs, nonidentical near pairs of equal slope", *map(sum, zip(*near)))
    scans = [check_rounding(n) for n in range(2, 9)]
    print("Ascending scan trials and errors at test precisions", *map(sum, zip(*scans)))
    print("PASS. These are finite checks of selected proof steps.")
