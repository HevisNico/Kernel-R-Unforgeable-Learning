"""Deterministic research fixtures. No key material is printed or stored."""
from math import comb
from typing import NamedTuple


class Rank(NamedTuple):
    index: int
    count: int


def rank(word, n):
    """Colexicographic order in a fixed-weight binary type."""
    if not (0 <= word < 1 << n):
        raise ValueError("Invalid tape")
    # Descend Pascal's triangle. C(i-1,k) words have the next bit zero.
    k = word.bit_count()
    size = q = comb(n, k)
    index = 0
    for i in range(n, 0, -1):
        zero = q*(i-k)//i
        if word >> (i-1) & 1:
            index += zero
            k -= 1
            q -= zero
        else:
            q = zero
    assert 0 <= index < size and k == 0 and q == 1
    return Rank(index, size)


def take(r, bits):
    m = 1 << bits
    return r.index % m if r.index < r.count//m*m else None


def raw(x, parity, n, bits, reveal_unequal):
    """Each endpoint uses the same lower-endpoint tape x. The other knows x
    by its own tape and the public XOR, or by its tape and public 1+A-B.
    """
    assert 0 <= parity < 1 << n and 0 <= x < 1 << n
    index, count = 0, 1
    for value in range(1 if reveal_unequal else 2):
        chunk = length = 0
        for j in range(n):
            if (parity >> j) & 1 == value:
                chunk |= ((x >> j) & 1) << length
                length += 1
        a, b = rank(chunk, length)
        index, count = index*b+a, count*b
    return take(Rank(index, count), bits)


def split(r, bits):
    """Public class and private local rank. A short class aborts."""
    m = 1 << bits
    if r.count < m:
        return "short", r
    width = (r.count//m-1)*m
    if r.index >= width:
        return "last", Rank(r.index-width, r.count-width)
    return "full", Rank(r.index, width)


def offsets(replies):
    """Star centered at the first participant. XOR of the edge bits on the
    path from the center to each participant can also implement a tree.
    """
    return (0, *replies)


def offset(diffs, bits):
    # Self-dual majority, with ties going to the first reader.
    return sum((sum((x >> j) & 1 for x in diffs)*2 > len(diffs)) << j
               for j in range(bits))


def recover(own, i, replies, bits):
    """Local reader using only its own word and the public replies."""
    d = offsets(replies)
    return own ^ d[i] ^ offset(d, bits)


def star(words, bits):
    # In a physical protocol each pair submits one private bit per gate.
    # This harness centralizes inputs only to simulate the ideal interface.
    assert words and all(0 <= v < 1 << bits for v in words)
    replies = tuple(words[0] ^ other for other in words[1:])
    outputs = [recover(v, i, replies, bits) for i, v in enumerate(words)]
    assert len(set(outputs)) == 1
    return replies, outputs[0]


def assist(residual, pad, common, bits):
    """One reader in a final block joins the other readers' agreement."""
    m = 1 << bits
    i, q = residual
    assert m <= q < 2*m and 0 <= pad < 2*m and 0 <= i < q and 0 <= common < m
    public = i ^ pad                         # bits+1 private-input calls
    sponsor_copy = public ^ pad
    shift = (sponsor_copy-common) % q        # ordinary public message
    restored = (i-shift) % q
    assert restored == common
    return public, shift


def assisted(ranks, bits):
    """Success returns the public transcript and agreed test value. The
    weights or type sizes can be public. The sponsor never announces its rank.
    """
    classes, local = zip(*(split(r, bits) for r in ranks))
    if "short" in classes or classes.count("last") > 1:
        return None
    ordinary = [i for i, c in enumerate(classes) if c == "full"]
    words = [take(local[i], bits) for i in ordinary]
    if "last" not in classes:
        replies, common = star(words, bits)
        return (classes, replies), common
    # The first full reader needs one extra independent (bits+1)-bit pad.
    joint = take(local[ordinary[0]], 2*bits+1)
    if joint is None:
        return None
    assert words[0] == joint % (1 << bits)
    replies, common = star(words, bits)
    extra = assist(local[classes.index("last")], joint >> bits, common, bits)
    return (classes, replies, extra), common
