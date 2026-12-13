"""Public record combinatorics. Labels 0 and 2 are rejections, 1 is a match.

The decoder reconstructs public records only. No secret material is needed.
"""
from collections import defaultdict
from itertools import combinations
from math import comb
from typing import NamedTuple

EDGES = tuple(combinations(range(6), 2))


def pool(edge):
    """The six edges between the four remaining readers."""
    return tuple(f for f in EDGES if set(f).isdisjoint(edge))


def pieces(record):
    """Yield (width, left anchor, right anchor), start in fixed public order."""
    i = 0
    while i < len(record):
        if record[i] == 1:
            i += 1
            continue
        j = i+1
        while j < len(record) and record[j] != 1:
            j += 1
        while j-i >= 3:
            width = min(2, j-i-2)
            yield (width, record[i], record[i+width+1]), i+1
            i += width+1
        i = j


def groups(record):
    out = defaultdict(list)
    for context, i in pieces(record):
        out[context].append(i)
    return sorted(out.items())


def size(counts):
    total = 1
    n = 0
    for a in counts:
        total *= comb(n+a, a)
        n += a
    return total


def rank(symbols, alphabet):
    counts = tuple(symbols.count(a) for a in range(alphabet))
    ways = radix = size(counts)
    left = list(counts)
    n = len(symbols)
    value = 0
    for a in symbols:
        value += ways * sum(left[:a]) // n
        ways = ways * left[a] // n
        left[a] -= 1
        n -= 1
    return counts, value, radix


def unrank(counts, value):
    ways = size(counts)
    if not 0 <= value < ways:
        raise ValueError("outside type class")
    left = list(counts)
    for n in range(sum(left), 0, -1):
        for a, count in enumerate(left):
            width = ways * count // n
            if value < width:
                yield a
                ways = width
                left[a] -= 1
                break
            value -= width


class Code(NamedTuple):
    anchors: bytes
    counts: tuple
    value: int
    total: int


def encode(record):
    if any(v not in (0, 1, 2) for v in record):
        raise ValueError("unexpected label")
    anchors = bytearray(record)
    value, total = 0, 1
    counts = []
    for (width, _, _), starts in groups(record):
        symbols = []
        for i in starts:
            symbol = sum((record[i+j]//2) << j for j in range(width))
            symbols.append(symbol)
            anchors[i:i+width] = bytes(width)
        hist, digit, radix = rank(symbols, 1 << width)
        value += digit*total
        total *= radix
        counts.append(hist)
    return Code(bytes(anchors), tuple(counts), value, total)


def decode(code):
    out = bytearray(code.anchors)
    value = code.value
    for ((width, _, _), starts), hist in zip(groups(out), code.counts, strict=True):
        if len(hist) != 1 << width or sum(hist) != len(starts):
            raise ValueError("bad histogram")
        value, digit = divmod(value, size(hist))
        for i, a in zip(starts, unrank(hist, digit), strict=True):
            for j in range(width):
                out[i+j] = 2*((a >> j) & 1)
    if value:
        raise ValueError("unused rank")
    return bytes(out)


def combine(codes, edges):
    value, total = 0, 1
    for e in edges:
        c = codes[e]
        value += c.value*total
        total *= c.total
    return value, total


def split(value, total, k, margin=160):
    if not (k >= 1 and margin >= 0 and 0 <= value < total):
        raise ValueError("invalid rank or parameters")
    if total < 1 << (k+margin):
        raise ValueError("capacity")
    if value >= (total >> k) << k:
        raise ValueError("last interval")
    return value % (1 << k), value >> k
