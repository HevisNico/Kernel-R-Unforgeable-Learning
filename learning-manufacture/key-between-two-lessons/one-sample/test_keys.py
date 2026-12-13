"""Synthetic exact counts, agreement checks and a correction experiment."""
from collections import Counter, defaultdict
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import sys
from agreement import Rank, assisted, rank, raw, recover, star, take
from limits import group, sum_abort, xor_abort

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"reader-memory"))
from linear_check import helper, locate
from pinned import setup, bounds, timing, bridge

if not __debug__:
    raise RuntimeError("Enable assertions")


def balanced(table, m):
    assert table
    for counts in table.values():
        assert len(counts) == m and len(set(counts.values())) == 1


def raw_tests():
    for n in range(1, 8):
        for summed in (True, False):
            counts = defaultdict(Counter)
            bad = 0
            for a, b in product(range(1 << n), repeat=2):
                parity = a ^ b
                # A,B use the original public sum 1+A-B or just their XOR.
                public = (parity, a & parity) if summed else (parity,)
                key = raw(a, parity, n, 2, summed)
                assert key == raw(b ^ parity, parity, n, 2, summed)
                if key is None:
                    bad += 3**(n-a.bit_count()+b.bit_count())
                else:
                    counts[public, a.bit_count(), b.bit_count()][key] += 1
            if counts:
                balanced(counts, 4)
            if summed:
                assert sum_abort(n, 2) == bad
            else:
                assert xor_abort(n, 2, n) == (bad, bad)
                lo, hi = xor_abort(n, 2, 1)
                assert lo <= bad <= hi
    print("PASS  Exhaustive public sum and XOR types through seven slots, both abort formulas")


def group_tests():
    # Exhaust every pair of tapes, including weights, flags and rescue messages.
    n, bits = 8, 2
    ranks = [rank(x, n) for x in range(1 << n)]
    for w in range(n+1):
        assert [r.index for x, r in enumerate(ranks) if x.bit_count() == w] == list(range(comb(n, w)))
    counts = defaultdict(Counter)
    regular = rescued = rejected = simple = 0
    for a, b in product(range(1 << n), repeat=2):
        wt = a.bit_count(), b.bit_count()
        weight = 3**(n-wt[0]+wt[1])
        pair = ranks[a], ranks[b]
        if any(take(r, bits) is None for r in pair):
            simple += weight
        result = assisted(pair, bits)
        if result is None:
            rejected += weight
            continue
        transcript, key = result
        counts[wt, transcript][key] += 1
        if "last" in transcript[0]:
            rescued += 1
        else:
            regular += 1
    assert regular and rescued
    balanced(counts, 4)
    d, _, s, r = group(n, 2, bits)
    assert (d, s, r) == (16**n, simple, rejected)
    print(f"PASS  All 65536 tape pairs, {len(counts)} balanced successful views, "
          f"{rescued} successful assisted pairs")

    # Six one-bit readers. Marginalizing the unused full-block indices
    # leaves five one-bit words and one independent two-bit pad.
    six = defaultdict(Counter)
    extra = defaultdict(Counter)
    for words in product(range(2), repeat=6):
        replies, key = star(words, 1)
        six[replies][key] += 1
        extra[replies, words[0]][key] += 1
    balanced(six, 2)
    for last in range(6):
        for size in (2, 3):
            views = defaultdict(Counter)
            for msg in range(size):
                for pad in range(4):
                    for words in product(range(2), repeat=5):
                        ranks = [Rank(words[0]+2*pad, 10)]
                        ranks += [Rank(x, 4) for x in words[1:]]
                        ranks.insert(last, Rank(msg, size))
                        transcript, key = assisted(ranks, 1)
                        views[transcript][key] += 1
            balanced(views, 2)
    # A raw contribution bit in addition to the public star fixes the
    # common bit. The exact proof must exclude even this extra observation.
    assert len(extra) == 64 and all(len(c) == 1 for c in extra.values())
    print("PASS  Six one-bit readers, every final-block position and size, observation control")


def sample(rnd, n, alternate):
    x = rnd.getrandbits(n) & rnd.getrandbits(n)
    return x ^ ((1 << n)-1 if alternate else 0)


def full_size():
    rnd = Random(690739)
    for people, n in ((2, 739), (6, 745)):
        x = [take(rank(sample(rnd, n, j % 2), n), 256) for j in range(people)]
        assert None not in x
        star(x, 256)
    n = 741
    data = [rank(sample(rnd, n, j % 2), n) for j in range(6)]
    assert assisted(data, 256)[0][0] == ("full",)*6
    # Force the rare branch on a real weight class in every role.
    for i in range(6):
        rare = rank((1 << 49)-1, n)
        assert 1 << 256 < rare.count < 1 << 257
        test = data[:]
        test[i] = rare
        assert assisted(test, 256)[0][0][i] == "last"
        test[(i+1) % 6] = rare
        assert assisted(test, 256) is None
    print("PASS  256-bit agreement, all six rare roles forced, double exception aborts")


def protected(link):
    # Private iid tapes and the late seed below are reproducible fixtures.
    # No entropy is attributed to the pseudo-random test generator.
    n, width = 6400, 4096
    rnd = Random(694096)
    words = [take(rank(sample(rnd, n, j % 2), n), width) for j in range(6)]
    assert None not in words
    for flips in range(17):
        replies = [words[0] ^ word for word in words[1:]]
        for k in rnd.sample(range(5*width), flips):
            replies[k//width] ^= 1 << (k % width)
        decoded = [recover(x, i, replies, width) for i, x in enumerate(words)]
        check = helper(link, decoded[0])
        assert check < 1 << 352
        corrected = []
        for candidate in decoded:
            diff = locate(link, check ^ helper(link, candidate), 0)
            assert diff.bit_count() <= flips and candidate ^ diff == decoded[0]
            corrected.append(candidate ^ diff)
        seed = rnd.getrandbits(width-1)
        outputs = [link.systematic(x, seed, width, 256) for x in corrected]
        assert len(set(outputs)) == 1
    # Exercise radius 16 at a single leaf and rejection at 17.
    for i in range(1, 6):
        for nerr in (16, 17):
            replies = [words[0] ^ word for word in words[1:]]
            replies[i-1] ^= (1 << nerr)-1
            ref = recover(words[0], 0, replies, width)
            candidate = recover(words[i], i, replies, width)
            try:
                delta = locate(link, helper(link, ref) ^ helper(link, candidate), 0)
            except link.Abort:
                assert nerr == 17
            else:
                assert nerr == 16 and candidate ^ delta == ref
    print("PASS  Six readers, 0 to 16 reply errors, five boundary corrections and five rejections")


def gate():
    """Probe the canonical FIRE once. The receiver equation is independent of G."""
    q = timing.Q
    timing.timing()
    high = q("1.38629437")*timing.minus(q("1.38629436")*q(".284"), 1)
    low = q("1.38629436")*timing.minus(q("1.38629437")*q(".112"), 0)
    assert q("1.766") < q("1.978") < q("2.018") < q("2.05") < q("2.09") < q("2.128")
    assert q("2.05")-q("1.766") == q(".284") and q("2.09")-q("1.978") == q(".112")
    assert high+q(".12") < q("1.06") < low-q(".12")
    assert high < q(".936") and low > q("1.186")
    print("PASS  Single-sample current bounds, early < 0.936 and split > 1.186")
    cells = bridge.cells
    count = 0
    for device in product((-1, 1), repeat=7):
        for (_, a, b), profile in bridge.profiles(device).items():
            f = profile.internal
            for tick, noise in product((2.05, 2.09), (-.12, .12)):
                current = cells.a*4**(f-tick) if f <= tick < f+1 else 0
                assert (current+noise > 1.06) == a ^ b
                count += 1
    print(f"PASS  {count} hybrid sample decisions including clock and amplitude endpoints")


def memory(link):
    # A biased innovation flips a bit with a rule that depends on both histories.
    # Count the squared masses exactly on a small binary tree.
    weights = {(0, 0): 1}
    for i in range(6):
        joint = {}
        for (x, y), w in weights.items():
            for u, v in product(range(2), repeat=2):
                a = u ^ (y & 1)
                b = v ^ (x & 1) ^ a
                joint[2*x+a, 2*y+b] = w*(1 if u else 3)*(1 if v else 3)
        weights = joint
        assert sum(weights.values()) == 16**(i+1)
        assert sum(w*w for w in weights.values()) == 100**(i+1)
    n = link.N
    rnd = Random(690016)
    x = y = 0
    for _ in range(n):
        a = int(rnd.randrange(4) == 0) ^ (y & 1)
        b = int(rnd.randrange(4) == 0) ^ (x & 1) ^ a
        x, y = 2*x+a, 2*y+b
    public = x ^ y ^ sum(1 << j for j in rnd.sample(range(n), 16))
    other = y ^ public
    corrected = other ^ locate(link, helper(link, x) ^ helper(link, other), 0)
    seed = rnd.getrandbits(n-1)
    assert x == corrected
    assert link.systematic(x, seed, n, 256) == link.systematic(corrected, seed, n, 256)
    print("PASS  Bounded-bias history tree and 6400-slot correction with feedback in the source")


if __name__ == "__main__":
    link, _ = setup(bounds.SHORT)
    gate()
    raw_tests()
    group_tests()
    full_size()
    protected(link)
    memory(link)
