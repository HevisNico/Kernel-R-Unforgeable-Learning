"""What a later record can say about the actual selected word.

Python 3.10+ and standard library only. Exact counting in a finite model.
The large case uses only integer cardinalities, not group operations.
"""
from collections import Counter
from itertools import product


def cardinalities():
    # Order used by Appendix V. D is the number of usable whole blocks.
    q = 2**252+27742317777372353535851937790883648493
    d = 2**384 // q
    assert d == 2**132-21 and q % 2 == 1
    assert (2**132-21)*q <= 2**384 < (2**132-20)*q
    print(f"D = 2^132 - 21 = {d}.")
    for a in (0, 1920):
        per_opening = d << (1920-a)
        per_view = per_opening << 256
        assert per_view*q*(1 << a) == d*q*(1 << 1920)*(1 << 256)
        assert (per_opening-1).bit_length() == 2052-a
        assert (per_view-1).bit_length() == 2308-a
        print(f"{a} disclosures: D x 2^{2176-a} words per view, "
              f"D x 2^{1920-a} per fixed opening.")
    # Odd step modulo any power of two visits every bin once per period.
    small, extra = divmod(d, 1 << 128)
    assert (small, extra) == (15, 2**128-21)
    assert d < 2**132 and d > 2**131
    print("128 first parities: 21 classes of size 15, remaining classes of size 16.")
    print("132 first parities: singleton classes at maximal disclosure and fixed opening.")


def memory():
    """Square-local part of the side-memory count for all disclosure masks."""
    checked = 0
    for disclosed in range(15):
        hidden = [i for i in range(4) if not (disclosed >> i) & 1]
        supplement = sum(1 << i for i in hidden[:-1])
        assert supplement.bit_count() == 3-disclosed.bit_count()
        for reference in range(16):
            rows = set()
            for word in range(16):
                parity = (word ^ reference).bit_count() & 1
                rows.add((parity, (word ^ reference) & disclosed, word & supplement))
            assert len(rows) == 16
            checked += 1
    print(f"{checked} disclosure/reference patterns: each parity and completed triple identify one word.")


def tiny():
    """Five squares. First parity = key. Four parities encode a rank below 15.

    A public reference rule gives the five loop reference parities 1, 0,
    1, 1, 0 in loop order. The public symbol is (r+2K) mod 5. The revealed
    triple in each square is chosen using the public symbol and earlier
    answers. The private comparison stores raw first parities only.
    """
    refs = (1, 0, 1, 1, 0)
    ref_rank = sum(refs[j] << (j-1) for j in range(1, 5))
    # Represent a view with a public symbol and fifteen revealed bits.
    # Within a view, count each (K, J) combination exactly once.
    count = 5*(1 << 15)
    seen = bytearray(count)
    tags = bytearray(2*count)
    ones = bytearray(2*count)
    parity = [w.bit_count() & 1 for w in range(16)]
    triple = [[(w >> i | w << (4-i)) & 7 for w in range(16)] for i in range(4)]
    accepted = 0
    for blocks in product(range(16), repeat=5):
        k = parity[blocks[0]] ^ refs[0]
        origin = sum(parity[blocks[j]] << (j-1) for j in range(1, 5))
        raw = origin ^ ref_rank
        if raw == 15:
            continue
        quotient, r = divmod(raw, 5)
        symbol = (r+2*k) % 5
        observed = 0
        for j, block in enumerate(blocks):
            start = (symbol+j+observed) % 4
            observed = 8*observed + triple[start][block]
        view = (symbol << 15) | observed
        flag = 1 << (3*k+quotient)
        assert not seen[view] & flag
        seen[view] |= flag
        idx = 2*view+k  # fixing view and K also fixes the opening
        tag = origin & 3
        assert not tags[idx] & (1 << tag)
        tags[idx] |= 1 << tag
        ones[idx] += origin & 1
        accepted += 1
    assert accepted == 983040 and set(seen) == {63}
    assert all(mask.bit_count() == 3 for mask in tags)
    assert set(ones) == {1, 2}
    # Independent histories with the same view. The nominated history has
    # identical marginal counts in either experiment. Test equality only
    # if an independent original record is explicitly available.
    counts = Counter()
    for actual, other in product(range(6), repeat=2):
        counts["pair"] += count
        if actual == other:
            counts["same word"] += count
        if actual//3 == other//3:
            counts["same opening"] += count
    assert counts == {"pair": 5898240, "same word": 983040, "same opening": 2949120}
    print(f"Toy: {16**5:,} words, {accepted:,} accepted, {count:,} views.")
    print("Each view: 6 histories, 2 keys, 3 histories per opening.")
    print("One private bit: largest class 2 of 3. Two bits: largest class 1 of 3.")
    print("5,898,240 ordered pairs at equal view. 2,949,120 match the opening. "
          "983,040 match the actual word.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    cardinalities()
    memory()
    tiny()
