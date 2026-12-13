"""Early polynomial check and late systematic map, using only synthetic inputs."""
from collections import Counter
from functools import lru_cache, partial
from random import Random

from early import EDGES, PREFIX, first, last
from linear_check import pattern
from pinned import bounds, pools, setup
from stream import Reader, compare_fields, sample


@lru_cache(maxsize=2)
def columns(link, point):
    """Public contribution of each bit to the residue and original fingerprint."""
    out = []
    rem, power = 1, 1
    for i in range(link.N):
        if i % 144 == 0:
            v = power
            power = link.gf_mul(power, point)
        out.append(rem | (v << 208))
        v <<= 1
        if v >> 144:
            v ^= link.F144
        rem <<= 1
        if rem >> 208:
            rem ^= link.G
    return tuple(out)


def direct(link, x, point):
    return link.rem(x) | (link.fingerprint(x, point) << 208)


def recover(link, difference, missing, point):
    link.need(0 <= difference < 1 << 352, "check size")
    delta = link.correct(0, missing, difference & ((1 << 208)-1))
    link.need(2*(delta & ~missing).bit_count()+missing.bit_count() <= 32, "radius")
    link.need(direct(link, delta, point) == difference, "confirmation")
    return delta


def test_check(link, point):
    rnd = Random(69001)
    for u in (0, 1, point, link.TAG):
        table = columns(link, u)
        for x in (0, 1, (1 << link.N)-1, 1 << (link.N-1), rnd.getrandbits(link.N)):
            assert link.xor_all(table[i] for i in link.positions(x)) == direct(link, x, u)
    x = rnd.getrandbits(link.N)
    for s in range(0, 33, 2):
        missing, flips = pattern(link.N, s, (32-s)//2, rnd)
        y = (x ^ flips) & ~missing
        diff = direct(link, x, point) ^ direct(link, y, point)
        assert y ^ recover(link, diff, missing, point) == x
    # Controlled errors outside the radius. A zero residue alone would pass.
    # This fixture checks the polynomial comparison, not a statistical rate.
    for i in (0, link.N-209):
        delta = link.G << i
        check = direct(link, delta, point)
        assert (check & ((1 << 208)-1)) == 0 and check >> 208
        try:
            recover(link, check, 0, point)
        except link.Abort as exc:
            assert str(exc) == "confirmation"
        else:
            raise AssertionError("missed nonzero fingerprint")
    print(f"PASS  n={link.N}, 20 column checks, 17 boundary corrections, "
          "2 nonzero confirmations rejected")


def acquire(link, six, size, point, prefixes, words):
    # The harness supplies a prefix buffer and the subsequent bits. Nothing
    # derived from the suffix of the public record enters the reader here.
    read = [Reader(link, six, i, size, build=partial(columns, point=point))
            for i in six.READERS]
    rnd = Random(69002)
    for k, (a, b) in enumerate(EDGES):
        x = words[a, b]
        count = prefixes[a, b].count(1)
        assert count < link.N
        f = (k*5) % 17
        missing, flips = pattern(link.N, 32-2*f, f, rnd)
        y = (x ^ flips) & ~missing

        def feed(value):
            # Handle arbitrary, non-byte-aligned boundaries.
            buf = value & ((1 << count)-1)
            used = count
            for i in range(count, link.N):
                while used >= 8:
                    yield buf & 255
                    buf >>= 8
                    used -= 8
                buf |= ((value >> i) & 1) << used
                used += 1
            assert used == 8
            yield buf

        read[a].take(b, feed(x), 0)
        read[b].take(a, feed(y), missing)
    return [r.packed() for r in read]


def check_split(records, words, cut):
    """Keep the private signs fixed while varying rank in each public frame."""
    def path(record, x):
        i = 0
        out = bytearray(record)
        for j, v in enumerate(record):
            if v == 1:
                # The two non-rejection letters are 1 and 3. Fix unused signs to 0.
                out[j] += 2*((x >> i) & 1)
                i += 1
        return out[0], Counter(zip(out, out[1:]))

    for e, record in records.items():
        alt = bytearray()
        for part in (record[:cut], record[cut:]):
            code = pools.encode(part)
            assert code.total > 1
            other = code._replace(value=(code.value+code.total//2) % code.total)
            changed = pools.decode(other)
            assert changed != part and pools.encode(changed) == other
            alt.extend(changed)
        assert path(record, words[e]) == path(alt, words[e])
    print("PASS  All 15 transition tables preserved across the split in alternate rankings")


def exercise(case):
    link, six = setup(case)
    words, codes = sample(case)
    records = {e: pools.decode(codes[e]) for e in EDGES}
    check_split(records, words, PREFIX[case])
    prefixes = {e: r[:PREFIX[case]] for e, r in records.items()}
    early = first(six, prefixes, case)
    test_check(link, early.point)
    print(f"  Point available at block {PREFIX[case]}, minimum log2 prefix size "
          f"(floor) {min(early.prefix_size.values()).bit_length()-1}")
    states = {size: acquire(link, six, size, early.point, prefixes, words)
              for size in (608, 432)}

    # Only the public scheduler sees the other ranks. Restore from packets.
    suffixes = {e: r[PREFIX[case]:] for e, r in records.items()}
    seeds = last(early, suffixes, case)
    for size, packets in states.items():
        widths = [8*len(packet) for packet in packets]
        base = 5*(case.n-8*size)+(8576 if size == 608 else 7296)+5*352
        assert widths == [base+416*i for i in six.READERS]
        restored = [Reader.restore(link, six, i, size, packet,
                                   decode=partial(recover, point=early.point))
                    for i, packet in enumerate(packets)]
        messages = {(a, b): restored[a].check[b] for a, b in EDGES}
        output = [r.finish(seeds, messages) for r in restored]

        # Uncompressed private inputs are used only by the independent oracle.
        for e, x in words.items():
            ref = link.help_word(x, early.point)
            assert messages[e] == ref.residue | (ref.check << 208)
        compare_fields(link, six, case, size, words, seeds, messages, output,
                       partial(direct, point=early.point))
        print(f"PASS  {size} bytes, 15 original checks, 6 restored readers, "
              f"all fields match, {min(widths)}..{max(widths)} bits")


if __name__ == "__main__":
    for c in (bounds.SHORT, bounds.LONG):
        exercise(c)
