"""One early point, fifteen late choices. Only public, synthetic data."""
from dataclasses import dataclass
from math import prod

from pinned import bounds, meters, pools, setup

PREFIX = {bounds.SHORT: 3584, bounds.LONG: 4096}
EARLY_BITS = 376
LOSS = 192
EDGES = pools.EDGES


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@dataclass(frozen=True)
class Bin:
    length: int
    rank: int

    @property
    def width(self):
        return min(18, self.length//8)


def dyadic(value, total):
    """Consecutive power-of-two intervals in decreasing order of size."""
    require(0 <= value < total, "prefix rank")
    # The first differing bit between total and value identifies the interval.
    # The trailing bits give the rank inside that interval.
    length = (total ^ value).bit_length()-1
    return Bin(length, value & ((1 << length)-1))


def columns(six, edge, width):
    if width == 18:
        return [bytes(int(i == j) for i in range(18)) for j in range(18)]
    # Only short fragments need globally distinct columns. 15 * 17 = 255.
    start = EDGES.index(edge)*17
    return [six.column(start+j, 18) for j in range(width)]


def contribution(six, edge, digit):
    width = digit.width
    if not width:
        return 0
    data = (digit.rank % (1 << (8*width))).to_bytes(width, "little")
    return int.from_bytes(six.linear(columns(six, edge, width), data), "little")


def pivots(donors, bins):
    # For a full contribution use its identity block. Otherwise use the first
    # eighteen available columns in edge order. Each selection is a byte prefix.
    full = next((f for f in donors if bins[f].width == 18), None)
    if full is not None:
        return {f: 18 if f == full else 0 for f in donors}
    left = 18
    taken = {}
    for f in donors:
        taken[f] = min(left, bins[f].width)
        left -= taken[f]
    require(left == 0, "too few early bytes")
    return taken


def residual(donors, bins):
    take = pivots(donors, bins)
    value = width = 0
    for f in donors:
        skip = 8*take[f]
        value |= (bins[f].rank >> skip) << width
        width += bins[f].length-skip
    assert width == sum(bins[f].length for f in donors)-144
    assert 0 <= value < 1 << width
    return value, width


@dataclass(frozen=True)
class Early:
    point: int
    # The following three fields stay with the public scheduler.
    prefix_size: dict
    bins: dict
    remainder: dict


def first(six, records, case):
    require(set(records) == set(EDGES), "missing prefix")
    require(all(len(s) == PREFIX[case] for s in records.values()), "prefix length")
    codes = {f: pools.encode(records[f]) for f in EDGES}
    bins = {f: dyadic(c.value, c.total) for f, c in codes.items()}
    point = 0
    for f in EDGES:
        point ^= contribution(six, f, bins[f])
    sizes, remainder = {}, {}
    for e in EDGES:
        donors = pools.pool(e)
        sizes[e] = prod(codes[f].total for f in donors)
        require(sizes[e] >= 1 << EARLY_BITS, "early capacity")
        lost = sum(codes[f].total.bit_length()-1-bins[f].length for f in donors)
        require(lost <= LOSS, "dyadic loss")
        remainder[e] = residual(donors, bins)
    return Early(point, sizes, bins, remainder)


def last(early, records, case):
    require(set(records) == set(EDGES), "missing suffix")
    require(all(len(s) == case.blocks-PREFIX[case] for s in records.values()),
            "suffix length")
    tail = {f: pools.encode(records[f]) for f in EDGES}
    seeds = {}
    for e in EDGES:
        v, total = pools.combine(tail, pools.pool(e))
        require(early.prefix_size[e]*total >= 1 << (case.k+160+LOSS+6),
                "joint capacity")
        z, width = early.remainder[e]
        # Suffix is the least significant digit. No pivot occurs in z.
        d, _ = pools.split(v+total*z, total << width, case.n-1)
        meters.check_word((d << 144) | early.point, case.k)
        seeds[e] = d
    return seeds


def check():
    from itertools import product
    link, six = setup(bounds.SHORT)
    assert link.FIELD_BITS == 144
    for t in range(1, 257):
        table = [Bin(j, r) for j in range(t.bit_length()-1, -1, -1)
                 if (t >> j) & 1 for r in range(1 << j)]
        assert [dyadic(i, t) for i in range(t)] == table
    print("PASS  All 32,896 ranks for sizes 1 through 256")

    # A byte multiplication table with each nonzero row invertible.
    assert all(len(set(six.M[x])) == 256 for x in range(1, 256))
    assert len({c[1] for f in EDGES for c in columns(six, f, 17)}) == 255
    shapes = [(18, 18, 0, 0, 0, 0), (17, 0, 0, 1, 0, 0), (3,)*6,
              (2, 4, 9, 0, 7, 1), (0, 0, 0, 0, 0, 18)]
    for e, shape in product(EDGES, shapes):
        donors = pools.pool(e)
        bins = {f: Bin(8*w+i, 0) for i, (f, w) in enumerate(zip(donors, shape))}
        take = pivots(donors, bins)
        vectors = []
        for f in donors:
            for j in range(8*take[f]):
                edited = dict(bins)
                edited[f] = Bin(bins[f].length, 1 << j)
                assert residual(donors, edited)[0] == 0
                vectors.append(contribution(six, f, edited[f]))
        assert len(vectors) == meters.dimension(vectors) == 144
        unselected, width = residual(donors, bins)
        assert unselected == 0
        all_ones = {f: Bin(b.length, (1 << b.length)-1) for f, b in bins.items()}
        assert residual(donors, all_ones) == ((1 << width)-1, width)
        k = 0
        for f in donors:
            for j in range(8*take[f], bins[f].length):
                edited = dict(bins)
                edited[f] = Bin(bins[f].length, 1 << j)
                assert residual(donors, edited) == (1 << k, width)
                k += 1
        assert k == width
    print("PASS  75 donor layouts, 144 independent pivot bits, no pivot in residual")

    # Small exhaustive copy of the joint counting step, including other-edge
    # offset, residual, tail, complete intervals and an incomplete interval.
    from collections import Counter
    for offset in range(4):
        counts = Counter()
        for a, b, z, v in product(range(2), range(2), range(4), range(7)):
            u = offset ^ (a | b << 1) ^ z
            joint = v+7*z
            if joint < 24:
                counts[u, joint % 8] += 1
        assert counts == Counter({(u, d): 3 for u in range(4) for d in range(8)})
    # A broken version that reuses a pivot can have uniform marginals and
    # still put the two outputs on the diagonal instead of the full product.
    broken = Counter((u, u) for u in range(4))
    assert sum(abs(4*broken[u, d]-1) for u, d in product(range(4), repeat=2)) == 24
    print("PASS  Four offsets, 448 toy inputs, joint multiplicity three on complete intervals")
    # For 256 field points, a list of m degree-one polynomials X + j
    # has exactly m possible roots. The menu-size penalty can be tight.
    for m in (1, 2, 16, 256):
        assert sum(any((u ^ j) == 0 for j in range(m)) for u in range(256)) == m
    print("PASS  Reused toy pivot has joint TV 3/4, linear root lists attain m/256")
    for step, n, reason in ((first, 3584, "early capacity"),
                            (last, 20480-3584, "joint capacity")):
        try:
            arg = six if step == first else Early(0, dict.fromkeys(EDGES, 1 << 376), {}, {})
            step(arg, dict.fromkeys(EDGES, bytes([1])*n), bounds.SHORT)
        except ValueError as exc:
            assert str(exc) == reason
        else:
            raise AssertionError("insufficient public record accepted")
    print("PASS  Reject insufficient early and joint capacities")


if __name__ == "__main__":
    check()
