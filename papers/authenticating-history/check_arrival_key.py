"""Independent finite checks of arrival-key.md. Public test data only.

Run with Python 3.10+ and assertions on. This script prints no key material.
The general statement for arbitrary adaptive disclosures uses the proof.
"""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

k = SimpleNamespace(**run_path(str(Path(__file__).with_name("contact_key.py"))))


def multiply(a, b):
    """Independent carryless polynomial product, then long division."""
    p = 0
    for bit in range(7):
        if a & (1 << bit):
            p ^= b << bit
    while p.bit_length() > 7:
        p ^= 0b10000011 << (p.bit_length()-8)
    return p


def check_field():
    table = [[multiply(a,b) for b in range(128)] for a in range(128)]
    for a, row in enumerate(table):
        for b, value in enumerate(row):
            assert k._gf_product(a,b) == value
        if a:
            assert sorted(row) == list(range(128))
    assert k.BLOCKS == 50 and k.WIDTH == 8 and k.ROWS == 37 and k.BITS == 256
    points = range(1, k.BLOCKS+1)
    pairs = [i ^ j for i in points for j in points if i < j]
    assert len(pairs) == 1225 and all(x != 0 and 1 in table[x] for x in pairs)
    print("All 16384 products verified. Each nonzero multiplier is bijective.")
    print("All 1225 pair differences are nonzero field elements.")


def ticks_for(order):
    ticks = [None]*len(order)
    for position, label in enumerate(order):
        ticks[label] = position*17+2
    return ticks


def permutations_check():
    counts = Counter()
    for rank, order in enumerate(permutations(range(8))):
        observed = k._arrival_symbol(ticks_for(order))
        assert observed == rank % 128
        counts[observed] += 1
    assert len(counts) == 128 and set(counts.values()) == {315}
    print("40320 orders checked. Each seven-bit symbol has exactly 315 preimages.")


def oracle(symbols):
    # Evaluate each row directly by repeated multiplication from coefficient 1.
    # This packs bits separately, not by the module's accumulator.
    values = []
    for row in range(37):
        current = 0
        for column, symbol in enumerate(symbols, 1):
            if symbol:
                weight = 1
                for _ in range(row):
                    weight = multiply(weight, column)
                current ^= multiply(symbol, weight)
        values.extend((current >> i) & 1 for i in range(7))
    return sum(bit << i for i, bit in enumerate(values[:256])).to_bytes(32, "big")


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            bit = value.bit_length()
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    return len(pivots)


def projection():
    basis = []
    for i, j in product(range(50), range(7)):
        symbols = [0]*50
        symbols[i] = 1 << j
        projected = k._project(symbols)
        assert projected == oracle(symbols)
        basis.append(int.from_bytes(projected, "big"))
    assert rank(basis) == 256
    assert k._project([0]*50) == bytes(32)
    # Representative choices. The proof covers every set of 13 columns.
    for step in (1, 3, 7, 11, 17):
        for start in range(50):
            known = {(start+i*step) % 50 for i in range(13)}
            assert len(known) == 13
            assert rank(v for i, v in enumerate(basis) if i//7 not in known) == 256
    for d in range(14):
        assert (factorial(8)**(50-d)) % (1 << 256) == 0
    assert (factorial(8)**36) % (1 << 256) != 0
    assert comb(50,13) == 354860518600
    print("350 binary basis vectors match the independent projection.")
    print("250 sampled sets of 13 disclosures leave binary rank 256.")
    print("Exact divisibility for 0 through 13 disclosures, no divisibility at 14.")


def small_tree():
    # Miniature example: five distinct nonzero points in GF(8), three rows.
    # Reveal two symbols, choosing the second index from the first reply.
    def mul3(x, y):
        p = 0
        for i in range(3):
            if (x >> i) & 1:
                p ^= y << i
        while p >= 8:
            p ^= 0b1011 << (p.bit_length()-4)
        return p

    records = Counter()
    for word in product(range(8), repeat=5):
        row0 = row1 = row2 = 0
        for point, y in enumerate(word, 1):
            row0 ^= y
            row1 ^= mul3(y, point)
            row2 ^= mul3(y, mul3(point, point))
        index = 1+word[0] % 4
        records[(word[0], index, word[index], row0, row1, row2)] += 1
    assert len(records) == 64*512 and set(records.values()) == {1}
    print("Small adaptive model: all 64 transcripts admit all 512 outputs equally.")


def refuse(fn, *args):
    try:
        fn(*args)
    except k.NoKey:
        return
    raise AssertionError("Invalid input accepted")


def integration():
    def word(prime):
        return bytes(int((i*i+i+3) % prime < prime//2) for i in range(k.N))
    x, y = word(17), word(19)
    first = [(.025,.52) if v else (.52,.025) for v in x]
    later = [(.40 if v else .10,.25) for v in y]
    # All public fixtures here are deterministic and have zero secret entropy.
    orders = list(permutations(range(8)))
    ranks = [(317*i+107) % len(orders) for i in range(50)]
    ticks = [t for r in ranks for t in ticks_for(orders[r])]
    private = dict(enumerate(ticks))
    result = k.derive_with_arrivals(first, later, private)
    old = k.derive(first, later)
    mask = oracle([r % 128 for r in ranks])
    assert len(result) == 32 and result == bytes(a ^ b for a,b in zip(mask, old))
    assert result == k.derive_with_arrivals(first.copy(), later.copy(), dict(reversed(list(private.items()))))
    assert result == k.derive_with_arrivals(first, later, {i:3*t+5 for i,t in private.items()})
    other = ticks_for(orders[ranks[0]+1])+ticks[8:]
    assert sorted(other[:8]) == sorted(ticks[:8])
    assert result != k.derive_with_arrivals(first, later, dict(enumerate(other)))
    for bad in (None, sorted(ticks), ticks, {}, dict(enumerate(ticks[:-1])),
                dict(enumerate(ticks+[0])), dict(enumerate(ticks, 1)),
                {False:ticks[0], **dict(enumerate(ticks[1:], 1))}, dict.fromkeys(range(400), 0)):
        refuse(k.derive_with_arrivals, first, later, bad)
    for bad in (True, -1, 2**64, 3., None, ticks[1]):
        refuse(k.derive_with_arrivals, first, later, {**private, 0:bad})
    refuse(k.derive_with_arrivals, first[:-1], later, private)
    refuse(k.derive_with_arrivals, first, later[:-1], private)
    refuse(k.derive_with_arrivals, [(.52,.025)]*401, later, private)
    print("New capture, complete copy, same public data and refusal paths verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    permutations_check()
    check_field()
    projection()
    small_tree()
    integration()
