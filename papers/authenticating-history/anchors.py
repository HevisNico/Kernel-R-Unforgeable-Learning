"""Exact checks for the anchor moments. Python 3.10+, standard library.

The source is 48 independent uniform bytes. There is no public helper.
This reference implementation uses public test data and variable-time arithmetic.
"""
from collections import Counter, defaultdict
from itertools import product


BYTE = 0x11B  # z^8 + z^4 + z^3 + z + 1
TINY = 0x7    # z^2 + z + 1


def mul(a, b, polynomial):
    """Bit i is the coefficient of z^i."""
    limit = 1 << (polynomial.bit_length() - 1)
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & limit:
            a ^= polynomial
    return result


def moments(n, k, polynomial):
    points = range(1, n + 1)
    row = (1,) * n
    for _ in range(k):
        yield row
        row = tuple(mul(x, a, polynomial) for x, a in zip(row, points, strict=True))


def dot(row, source, polynomial):
    result = 0
    for x, y in zip(row, source, strict=True):
        result ^= mul(x, y, polynomial)
    return result


ROWS = tuple(moments(48, 32, BYTE))


def derive(source: bytes) -> bytes:
    """Return moments 0 through 31 in order, at byte points 1 through 48."""
    if not isinstance(source, bytes):
        raise TypeError("source must be bytes")
    if len(source) != 48:
        raise ValueError("expected exactly 48 anchor bytes")
    return bytes(dot(row, source, BYTE) for row in ROWS)


def rank(rows, polynomial):
    """Eliminate by cross multiplication in characteristic two."""
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                pivots[i] = row
                break
            other = pivots[i]
            row = tuple(mul(other[i], x, polynomial) ^ mul(row[i], y, polynomial)
                        for x, y in zip(row, other, strict=True))
    return len(pivots)


def check_bytes():
    assert derive(bytes(48)) == bytes(32)
    assert derive(bytes([1]) + bytes(47)) == bytes([1]) * 32
    sample = derive(bytes(range(48)))
    assert sample.hex() == ("0050816f65d7fc14d7bca59e166621d5"
                            "954c3b0451c63a5e892a4e32a7a2ecfd")
    for size in (47, 49):
        try:
            derive(bytes(size))
        except ValueError:
            continue
        raise AssertionError("accepted a source of the wrong length")
    assert rank(ROWS, BYTE) == 32
    print(f"Source 00 through 2f, moments 0 through 31: {sample.hex()}")
    for t in (16, 17):
        for exposed in (range(t), range(48 - t, 48), range(0, 2 * t, 2)):
            remaining = [tuple(x for i, x in enumerate(row) if i not in exposed)
                         for row in ROWS]
            assert rank(remaining, BYTE) == 48 - t
        print(f"{t} exposed bytes (first, last, alternating): conditional rank {48 - t}.")


def check_affine():
    """Three source symbols and two key symbols over GF(4).

    Test all ordered pairs of query rows, including zero and dependent rows.
    Additive constants relabel replies. On a fixed adaptive transcript
    the rows and constants are fixed, so the same fibre count applies.
    """
    words = list(product(range(4), repeat=3))
    key_rows = tuple(moments(3, 2, TINY))
    keys = [tuple(dot(row, x, TINY) for row in key_rows) for x in words]
    answers = {row: [dot(row, x, TINY) for x in words] for row in words}
    pairs = fibres = 0
    for a, b in product(words, repeat=2):
        counts = defaultdict(Counter)
        for u, v, k in zip(answers[a], answers[b], keys, strict=True):
            counts[u ^ 1, v ^ 2][k] += 1
        r = rank((a, b), TINY)
        joint = rank((a, b) + key_rows, TINY)
        assert len(counts) == 4 ** r
        for histogram in counts.values():
            assert len(histogram) == 4 ** (joint - r)
            assert set(histogram.values()) == {4 ** (3 - joint)}
        pairs += 1
        fibres += len(counts)
    # One zero map and 21 one-dimensional row spaces with 15 pairs each.
    assert pairs == 4096 and fibres == 1 + 315 * 4 + 3780 * 16
    print(f"GF(4): {len(words)} sources, {pairs:,} ordered row pairs, "
          f"{fibres:,} nonempty reply fibres. All conditional counts agree.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    check_bytes()
    check_affine()
