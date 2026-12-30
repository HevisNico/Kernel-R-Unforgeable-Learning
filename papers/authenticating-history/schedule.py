"""Pack comparison bits and one independent rank into a permutation. Python 3.10+.

Labels and ranks start at zero. Pair i compares labels 2*i and 2*i+1.
Pair positions are the most significant digits, in lexicographic order.
The last digit is the lexicographic rank of the unpaired labels.
"""
from itertools import permutations, product
from math import comb, factorial


def _capacity(d, ell, limit):
    if type(d) is not int or type(ell) is not int or not 0 <= 2*ell <= d:
        raise ValueError("need 0 <= 2*ell <= d")
    size = factorial(d) >> ell
    if type(limit) is not int or not 1 <= limit <= size:
        raise ValueError("rank limit exceeds capacity or is not positive")
    return size


def encode(d, comparisons, rank, limit):
    """Return a permutation with bit 1 exactly when the odd label comes first."""
    bits = tuple(comparisons)
    size = _capacity(d, len(bits), limit)
    if any(type(b) is not int or b not in (0, 1) for b in bits):
        raise ValueError("comparisons must be bits")
    if type(rank) is not int or not 0 <= rank < limit:
        raise ValueError("rank outside the permitted range")
    free = list(range(d))
    order = [None] * d
    for i, bit in enumerate(bits):
        t = len(free)
        size //= comb(t, 2)
        index, rank = divmod(rank, size)
        left = 0
        while index >= t - left - 1:
            index -= t - left - 1
            left += 1
        right = left + 1 + index
        order[free.pop(right)] = 2*i + 1 - bit
        order[free.pop(left)] = 2*i + bit
    labels = list(range(2*len(bits), d))
    for pos in free:
        size //= len(labels)
        index, rank = divmod(rank, size)
        order[pos] = labels.pop(index)
    return tuple(order)


def decode(order, ell, limit):
    """Return (comparison bits, rank), rejecting unused permutations."""
    order = tuple(order)
    d = len(order)
    size = _capacity(d, ell, limit)
    if any(type(x) is not int for x in order) or sorted(order) != list(range(d)):
        raise ValueError("order must permute the labels 0 through d-1")
    free = list(range(d))
    bits = []
    rank = 0
    for i in range(ell):
        t = len(free)
        even = free.index(order.index(2*i))
        odd = free.index(order.index(2*i + 1))
        bits.append(int(odd < even))
        left, right = sorted((even, odd))
        # Count all pairs starting before left, then those ending before right.
        index = comb(t, 2) - comb(t - left, 2) + right - left - 1
        size //= comb(t, 2)
        rank += index * size
        free.pop(right)
        free.pop(left)
    labels = list(range(2*ell, d))
    for pos in free:
        size //= len(labels)
        index = labels.index(order[pos])
        rank += index * size
        labels.pop(index)
    if rank >= limit:
        raise ValueError("unused rank")
    return tuple(bits), rank


def check_small():
    total = 0
    for d in range(8):
        for ell in range(d//2 + 1):
            size = factorial(d) >> ell
            seen = set()
            for order in permutations(range(d)):
                bits, rank = decode(order, ell, size)
                assert bits == tuple(int(order.index(i+1) < order.index(i))
                                     for i in range(0, 2*ell, 2))
                assert encode(d, bits, rank, size) == order
                assert (bits, rank) not in seen
                seen.add((bits, rank))
            assert len(seen) == (1 << ell) * size
            total += len(seen)
    print(f"Exhaustive round trips through seven blocks: {total}")


def check_limits():
    # Three comparisons fit for every 257-bit prime. Four need not fit.
    assert factorial(57) < 8 * (1 << 256) < 8 * (1 << 257) < factorial(58)
    q = 103 * (1 << 250) + 1
    assert q.bit_length() == 257 and 16*q > factorial(58)
    # Each prime factor p of q has 2^250 dividing ord_p(3), so p > sqrt(q).
    assert pow(3, (q-1)//2, q) == q-1
    limit = (1 << 257)**34
    assert factorial(1021) < 8 * limit <= factorial(1022)
    for d, bound in ((58, q), (58, 1 << 257), (1022, limit), (1022, factorial(1022) >> 3)):
        for bits in product(range(2), repeat=3):
            for rank in (0, 1, bound//2, bound-1):
                assert decode(encode(d, bits, rank, bound), 3, bound) == (bits, rank)
    print("Three comparisons fit at 58 and 1022 blocks. Four at 58 are not guaranteed.")


def check_rejections():
    unused = encode(5, (1, 0), 5, 6)
    limit = (1 << 257)**34
    boundary = encode(1022, (0, 1, 1), limit, limit+1)
    cases = [
        (encode, (3, (0, 1), 0, 1)), (encode, (2, (2,), 0, 1)),
        (encode, (3, (0,), -1, 3)), (encode, (3, (0,), 3, 3)),
        (encode, (3, (0,), 0, 4)), (encode, (3, (0,), 0, 0)),
        (decode, ((0, 0), 1, 1)), (decode, ((0, 2), 1, 1)),
        (decode, ((0, 1.0), 1, 1)), (decode, ((0, 1), -1, 1)),
        (decode, (unused, 2, 5)), (decode, (boundary, 3, limit)),
    ]
    for fn, args in cases:
        try:
            fn(*args)
        except ValueError:
            continue
        raise AssertionError((fn.__name__, args))
    print(f"Rejected malformed or unused inputs: {len(cases)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check_small()
    check_limits()
    check_rejections()
