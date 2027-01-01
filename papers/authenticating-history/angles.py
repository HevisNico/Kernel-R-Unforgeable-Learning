"""First arrivals and four-edge parity. Python 3.10+, standard library.

Samples are the two private READY sensor charges 0.01 time units after
the first isolated arrival. The recorder must establish this timing,
the second arrival and the pairing. Values alone cannot certify them.
The numerical check uses the prepared private-sum receiver equations.
It is neither a hardware measurement nor a test of physical randomness.
"""
from collections import Counter
from itertools import product
from math import exp, isfinite, log
from numbers import Real


def read_pair(a, b):
    """Return 0 for A first, 1 for B first. Reject an uncertain read."""
    for x in (a, b):
        if isinstance(x, bool) or not isinstance(x, Real) or not isfinite(x):
            raise ValueError("expected finite sensor charges")
    # Keep the worst permitted low reading, 0.025 + 0.24, below the gap.
    if b < 0.2651 and a > 0.275:
        return 0
    if a < 0.2651 and b > 0.275:
        return 1
    raise ValueError("expected one high and one low sensor")


def read_cycle(samples):
    """Read four pairs in cyclic order. Any failed read rejects the cycle."""
    ab, bc, cd, da = samples
    parity = 0
    for a, b in (ab, bc, cd, da):
        parity ^= read_pair(a, b)
    return parity


def check_receiver():
    rate = log(4)

    def h(u):
        return rate / (rate - 0.5) * (exp(-0.5 * u) - exp(-rate * u))

    rest = 0.025
    gain = (1 - rest) / h(0.02)
    minimum = 0.997 * gain * h(0.01)
    assert minimum > 0.490
    # Even the fastest sensor is still READY, and the late pulse is absent.
    assert 1.003 * gain * h(0.01) + rest < 1
    assert 0.30 + 0.01 < 0.57
    for scale, e, f in product((0.997, 1.003), (-0.24, 0.24), (-0.24, 0.24)):
        high, low = rest + scale * gain * h(0.01) + e, rest + f
        assert read_pair(high, low) == 0
        assert read_pair(low, high) == 1
    good = (rest + minimum, rest)
    invalid = [(0.5, 0.5), (0.50, 0.40), (0.01, 0.05), (0.27, rest),
               (0.50, 0.27), (float("nan"), rest), (0.5, -float("inf"))]
    for samples in [[good] * 3, [good] * 5] + [[good] * 3 + [p] for p in invalid]:
        try:
            read_cycle(samples)
        except ValueError:
            continue
        raise AssertionError("accepted an invalid cycle")
    print(f"Prepared receiver at 0.01: minimum displacement {minimum:.8f}.")
    return good


def reverse(edges, vertices):
    """Each reversed vertex flips both incident signs."""
    return tuple(edges[i] ^ vertices[i] ^ vertices[(i + 1) % 4] for i in range(4))


def check_square(pair):
    words = list(product((0, 1), repeat=4))
    orbits = set()
    for edges in words:
        bit = sum(edges) % 2
        assert read_cycle(pair if x == 0 else pair[::-1] for x in edges) == bit
        images = Counter(reverse(edges, v) for v in words)
        assert images == {w: 2 for w in words if sum(w) % 2 == bit}
        orbits.add(frozenset(images))
    assert len(orbits) == 2

    # Uniform independent edges. For any partial view, both parities
    # have exactly the same number of completions.
    for mask in range(15):
        positions = [i for i in range(4) if mask >> i & 1]
        counts = Counter((tuple(e[i] for i in positions), sum(e) % 2) for e in words)
        assert len(counts) == 2 ** (len(positions) + 1)
        assert set(counts.values()) == {2 ** (3 - len(positions))}
    print("16 assignments x 16 vertex reversals: two orbits of eight.")
    print("Uniform edges: both parities equiprobable on all 15 proper subsets.")

    # Reusing a vertex label twice cancels it. Replacing just the final
    # copy by an independent fair label supplies the missing randomness.
    resampled = Counter()
    for a, b, c, d in words:
        edges = (a ^ b, b ^ c, c ^ d, d ^ a)
        assert sum(edges) % 2 == 0
        for fresh in (0, 1):
            changed = edges[:3] + (d ^ fresh,)
            assert sum(changed) % 2 == a ^ fresh
            resampled[changed] += 1
    assert resampled == {w: 2 for w in words}
    print("Vertex labels alone: parity zero. One fresh corner: 16 words twice each.")


def check_first_view():
    """Five parallel cycles, each built from four fair signs.

    K is the first parity, 3 more encode a rank below 5, and the final
    parity affects the permanent bit Y together with K. At each cycle
    observe three edges, leaving out an edge chosen from earlier replies.
    C uses the additive toy group of order five. Count actual keys only.
    """
    hist = [0] * ((1 << 15)*10)
    accepted = 0
    # A row gives the three visible bits in cyclic order and the full parity.
    lookup = [[((w >> start | w << (4-start)) & 7, w.bit_count() & 1)
               for w in range(16)] for start in range(4)]
    for frame in range(1 << 20):
        observations = word = 0
        for i in range(5):
            visible, bit = lookup[(i + observations) % 4][(frame >> (4*i)) & 15]
            observations = 8*observations + visible
            word |= bit << i
        k, r = word & 1, (word >> 1) & 7
        if r >= 5:
            continue
        y = k ^ (word >> 4)
        c = (r + 2*k) % 5
        index = 10*observations + 5*y + c
        assert not hist[index] & (1 << k)
        hist[index] |= 1 << k
        accepted += 1
    assert accepted == 655360 and all(pair == 3 for pair in hist)
    print(f"Five cycles: {accepted:,} accepted frames, {len(hist):,} views, "
          "one completion per key in every view.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    check_square(check_receiver())
    check_first_view()
