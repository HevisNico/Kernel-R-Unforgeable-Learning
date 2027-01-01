"""Research key derivations in contact-key.md and arrival-key.md.

No RNG, files, console output, or fallback. The caller supplies the observed
records. The arrival variant also requires a fresh private timing record.
Use only in an isolated research environment. Python objects, timings and
memory are not protected against local observation.
"""
from itertools import groupby
from math import comb, isfinite

N = 401
BITS = 256


class NoKey(ValueError):
    """No key was issued. Do not repair, truncate, or pad a recording."""


def _pairs(readings):
    """Check length, numerical representation and finiteness."""
    try:
        it = iter(readings)
        for _ in range(N):
            a, b = next(it)
            if not all(type(v) in (float, int) and isfinite(v) for v in (a, b)):
                raise NoKey("Invalid reading")
            yield a, b
        sentinel = object()
        if next(it, sentinel) is not sentinel:
            raise NoKey("Unexpected extra reading")
    except (StopIteration, TypeError, ValueError, OverflowError):
        raise NoKey("Invalid capture") from None


def first_orders(readings):
    """Named (A,B) charges near age .010 on 401 distinct virgin cells."""
    result = []
    for a, b in _pairs(readings):
        if .44 <= a <= .60 and 0 <= b <= .05:
            result.append(0)
        elif .44 <= b <= .60 and 0 <= a <= .05:
            result.append(1)
        else:
            raise NoKey("Unresolved first contact")
    return bytes(result)


def later_orders(readings):
    """Named (A,B) onset times relative to each FIRE on one trained cell."""
    result = []
    for a, b in _pairs(readings):
        if not .219 <= b <= .281:
            raise NoKey("Invalid reference")
        if .059 <= a <= .141:
            result.append(0)
        elif .359 <= a <= .441:
            result.append(1)
        else:
            raise NoKey("Unresolved later contact")
    return bytes(result)


def _composition(lengths):
    """Colex rank of positive run lengths and number of possible lists."""
    if not lengths:
        return 0, 1
    cut = rank = 0
    for j, length in enumerate(lengths[:-1], 1):
        cut += length
        rank += comb(cut-1, j)
    return rank, comb(cut+lengths[-1]-1, len(lengths)-1)


def _rank(word):
    """Return rank and type size in the frame of the initial direction."""
    if type(word) is not bytes or not word or any(x > 1 for x in word):
        raise NoKey("Expected a nonempty binary word")
    lengths = ([], [])
    for x, group in groupby(word):
        lengths[x ^ word[0]].append(sum(1 for _ in group))
    low, low_count = _composition(lengths[0])
    high, high_count = _composition(lengths[1])
    return low+low_count*high, low_count*high_count


def _extract(word, bits):
    rank, size = _rank(word)
    q = 1 << bits
    if rank >= size-size % q:
        raise NoKey("Outside the balanced part of this type")
    return (rank % q) ^ (word[0]*(q-1))


def _share(word):
    if type(word) is not bytes or len(word) != N:
        raise NoKey("Wrong word length")
    return _extract(word, BITS).to_bytes(BITS//8, "big")


def first_share(charges):
    """Private share from the first encounters, in fixed physical order."""
    return _share(first_orders(charges))


def later_share(onsets):
    """Private share from the 401 subsequent ordered cycles."""
    return _share(later_orders(onsets))


def combine(first, later):
    """Join two private 32-byte shares from the same accepted episode."""
    if any(type(s) is not bytes or len(s) != BITS//8 for s in (first, later)):
        raise NoKey("Two complete shares required")
    return bytes(a ^ b for a, b in zip(first, later, strict=True))


def derive(charges, onsets):
    """Return exactly 32 private bytes or raise NoKey. Trusted inputs only."""
    first = first_orders(charges)
    later = later_orders(onsets)
    return combine(_share(first), _share(later))


# New acquisition only. The original two records alone never enter as a
# substitute for a missing arrival record. See arrival-key.md for the model.
BLOCKS, WIDTH, ROWS = 50, 8, 37


def _gf_product(a, b):
    """Polynomial basis of GF(128) modulo x^7+x+1, constant term first."""
    out = 0
    for _ in range(7):
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 128:
            a ^= 0x83
    return out


def _arrival_symbol(block):
    """Lexicographic permutation rank modulo 128, never break ties by ID."""
    if len(block) != WIDTH or any(type(t) is not int or not 0 <= t < 2**64 for t in block):
        raise NoKey("Expected eight unsigned 64-bit arrival ticks")
    if len(set(block)) != WIDTH:
        raise NoKey("Unresolved arrival order")
    remaining = list(range(WIDTH))
    rank = 0
    for index in sorted(remaining, key=block.__getitem__):
        rank = rank*len(remaining)+remaining.index(index)
        remaining.remove(index)
    return rank % 128


def _project(symbols):
    """37 Vandermonde rows, with the low 256 of 259 bits retained."""
    if len(symbols) != BLOCKS or any(type(x) is not int or not 0 <= x < 128 for x in symbols):
        raise NoKey("Invalid symbol vector")
    columns = list(symbols)
    packed = 0
    for j in range(ROWS):
        total = 0
        for i, value in enumerate(columns):
            total ^= value
            columns[i] = _gf_product(i+1, value)
        packed |= total << (7*j)
    return (packed & ((1 << BITS)-1)).to_bytes(BITS//8, "big")


def arrival_share(arrival_ticks):
    """Reduce 400 private upstream ticks in fixed physical cell order to 32 bytes.

    Input is a private dict {physical_cell_id: tick} for IDs 0 through 399.
    Sorted public timestamp lists are not this input. The caller must enforce
    private capture, genuine labels, source law, episode binding and single use.
    """
    n = BLOCKS*WIDTH
    if type(arrival_ticks) is not dict or len(arrival_ticks) != n:
        raise NoKey("Expected a mapping of 400 physical labels to ticks")
    snapshot = arrival_ticks.copy()
    if any(type(label) is not int or not 0 <= label < n for label in snapshot):
        raise NoKey("Invalid physical label")
    ticks = tuple(snapshot[i] for i in range(n))
    return _project([_arrival_symbol(ticks[i:i+WIDTH]) for i in range(0, BLOCKS*WIDTH, WIDTH)])


def derive_with_arrivals(charges, onsets, arrival_ticks):
    """New key for a fresh episode. Raises NoKey on refusal of any input."""
    timing = arrival_share(arrival_ticks)
    return combine(timing, derive(charges, onsets))
