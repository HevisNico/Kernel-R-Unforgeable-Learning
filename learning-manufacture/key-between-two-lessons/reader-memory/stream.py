"""One-pass private summaries with delayed public seeds.

A central harness holds synthetic reference inputs to check the six local
summaries. The bit counts refer to the serialised summaries at a fixed cut.
"""
from functools import lru_cache
from random import Random

from linear_check import columns, helper, locate, pattern
from pinned import bounds, bridge, meters, pools, setup
from readout import compare


@lru_cache(maxsize=None)
def layout(six, size, who, peer):
    """For each low byte give its projected column and destination offset."""
    slot = [i for i in range(6) if i != who].index(peer)
    block = [(176, 32), (160, 192+144*slot)]
    if size == 608:
        block.append((176, 912))
    block.extend([(48, 0 if who < peer else None), (48, 0 if who > peer else None)])
    out = [(col, off) for length, off in block for col in six.columns(length)]
    assert len(out) == size
    return out


def term(six, plan, i, v):
    col, offset = plan[i]
    if offset is None:
        return 0
    return int.from_bytes(col.translate(six.M[v]), "little") << (8*offset)


def add_bytes(six, plan, raw):
    assert len(raw) == len(plan)
    out = 0
    for i, v in enumerate(raw):
        out ^= term(six, plan, i, v)
    return out


def encode_positions(missing):
    pos = [i for i in range(missing.bit_length()) if (missing >> i) & 1]
    if len(pos) > 32 or any(i >= 8191 for i in pos):
        raise ValueError("outside the erasure budget")
    return sum(i << (13*j) for j, i in enumerate(pos + [8191]*(32-len(pos))))


def positions(code):
    pos = [(code >> (13*j)) & 8191 for j in range(32)]
    return sum(1 << i for i in pos if i != 8191)


class Reader:
    def __init__(self, link, six, who, size, *, build=columns, decode=locate):
        self.link, self.six, self.who, self.size = link, six, who, size
        self.build, self.decode = build, decode
        self.summary = 0
        self.high, self.check, self.flags = {}, {}, {}

    def take(self, peer, samples, missing):
        """One pass over zero-filled private bytes using public check columns."""
        plan = layout(self.six, self.size, self.who, peer)
        table = self.build(self.link)
        hi = syndrome = count = 0
        for i, v in enumerate(samples):
            if i < self.size:
                self.summary ^= term(self.six, plan, i, v)
            else:
                hi |= v << (8*(i-self.size))
            for j in self.link.positions(v):
                syndrome ^= table[8*i+j]
            count += 1
        assert count*8 == self.link.N
        self.high[peer], self.check[peer] = hi, syndrome
        if peer < self.who:
            self.flags[peer] = encode_positions(missing)

    def packed(self):
        """Fixed-length byte string immediately before helpers and seeds arrive."""
        width = 1072 if self.size == 608 else 912
        buf = bytearray(self.summary.to_bytes(width, "little"))
        for j in sorted(self.high):
            buf += self.high[j].to_bytes(self.link.N//8-self.size, "little")
            buf += self.check[j].to_bytes(44, "little")
            if j < self.who:
                buf += self.flags[j].to_bytes(52, "little")
        return bytes(buf)

    @classmethod
    def restore(cls, link, six, who, size, data, **rule):
        out = cls(link, six, who, size, **rule)
        cursor = 0

        def read(n):
            nonlocal cursor
            cursor += n
            return int.from_bytes(data[cursor-n:cursor], "little")

        out.summary = read(1072 if size == 608 else 912)
        for peer in range(6):
            if peer == who:
                continue
            out.high[peer] = read(link.N//8-size)
            out.check[peer] = read(44)
            if peer < who:
                out.flags[peer] = read(52)
        assert cursor == len(data)
        return out

    def finish(self, seeds, messages):
        """Consume the reference checks and the public seeds. No input replay."""
        link, six, m = self.link, self.six, self.size*8
        final = self.summary
        for j, high in self.high.items():
            edge = tuple(sorted((self.who, j)))
            plan = layout(six, self.size, self.who, j)
            if j < self.who:
                diff = messages[edge] ^ self.check[j]
                delta = self.decode(link, diff, positions(self.flags[j]))
                high ^= delta >> m
                low = (delta & ((1 << m)-1)).to_bytes(self.size, "little")
                final ^= add_bytes(six, plan, low)
            tail = link.toeplitz(high, seeds[edge], link.N-m, m)
            final ^= add_bytes(six, plan, tail.to_bytes(self.size, "little"))
        return final.to_bytes(1072 if self.size == 608 else 912, "little")


def sample(case):
    """Map the same public fixture through the two acquisition rules."""
    get = Random(12582026).getrandbits
    codes, words = {}, {}
    for e in pools.EDGES:
        lo, hi = meters.tapes(case.blocks, get)
        hw = bridge.profiles(bridge.skew(e))
        recovered = {}
        for a, b in bridge.cells.PHASES:
            result = [compare(row) for row in bridge.scenario(hw, a, b)]
            assert result == [(a, 1-b), (1-a, b), (1-a, b), (a, 1-b)]
            recovered[a, b] = result[0]
        record = bytearray()
        private = []
        for i in range(case.blocks):
            a, b = (lo >> i) & 1, (hi >> i) & 1
            x, y = recovered[a, b]
            record.append(x+y)
            if x+y == 1:
                assert a == b == x == 1-y
                private.append(x)
        assert len(private) >= case.n
        word = sum(v << i for i, v in enumerate(private[:case.n]))
        assert case.low <= word.bit_count() <= case.n-case.low
        meters.check_word(word, case.n)
        words[e], codes[e] = word, pools.encode(record)
    return words, codes


def exercise(case, size):
    link, six = setup(case)
    words, codes = sample(case)
    readers = [Reader(link, six, i, size) for i in six.READERS]
    rnd = Random(64001)
    for k, ((a, b), x) in enumerate(words.items()):
        f = (k*5) % 17
        missing, flips = pattern(case.n, 32-2*f, f, rnd)
        y = (x ^ flips) & ~missing
        readers[a].take(b, iter(x.to_bytes(case.n//8, "little")), 0)
        readers[b].take(a, iter(y.to_bytes(case.n//8, "little")), missing)

    # Destroy the input-side reader objects before forming any seed.
    state = [r.packed() for r in readers]
    del readers
    bits = [8*len(s) for s in state]
    core = 5*(case.n-8*size) + (8576 if size == 608 else 7296)
    assert bits == [core+1760+416*i for i in range(6)]
    seeds = {}
    for e in pools.EDGES:
        v, total = pools.combine(codes, pools.pool(e))
        s, _ = pools.split(v, total, case.k)
        meters.check_word(s, case.k)
        seeds[e] = s >> 144
    restored = [Reader.restore(link, six, i, size, s) for i, s in enumerate(state)]
    messages = {(a, b): restored[a].check[b] for a, b in pools.EDGES}
    output = [r.finish(seeds, messages) for r in restored]

    # Only the comparison below uses uncompressed reference inputs again.
    compare_fields(link, six, case, size, words, seeds, messages, output, helper)
    print(f"PASS  n={case.n} output={size} bytes, six restored readers, all local fields match")
    print(f"  Private bits per reader {bits[0]}..{bits[-1]}, raw input bits {case.n*5}")


def compare_fields(link, six, case, size, words, seeds, messages, output, check):
    expected = {}
    for e, x in words.items():
        assert messages[e] == check(link, x)
        y = link.systematic(x, seeds[e], n=case.n, m=size*8).to_bytes(size, "little")
        expected[e] = six.derive(y) if size == 608 else meters.compact_material(six, y)
    q = six.qwords(expected)
    rows = []
    for i, block in enumerate(output):
        auth = b"".join(v.auth for e, v in expected.items() if i in e)
        lab = six.mask(i, expected, "lab") if size == 608 else b""
        assert block == q[i]+six.mask(i, expected, "row")+auth+lab
        rows.append(six.add(six.local_row(i, block[:32]), block[32:192]))
    results = [six.recover(i, block[:32], rows) for i, block in enumerate(output)]
    assert all(v == six.add(*q) for v in results)
    if size == 608:
        assert six.add(*(six.add(six.local_lab(i, results[i]), b[912:])
                         for i, b in enumerate(output))) == bytes(160)
    assert len(six.tags(expected, rows)) == 60


if __name__ == "__main__":
    for c in (bounds.SHORT, bounds.LONG):
        for length in (608, 432):
            exercise(c, length)
