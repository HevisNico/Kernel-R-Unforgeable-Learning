"""Source controls for the crossed pulse table, M2 rings and public T4 replay."""
from collections import Counter, defaultdict
from csv import DictReader
from itertools import product

from model import BITS, ROOT, collect, counter_word, interval, observe, pack
from pulses import Circuit, FLAGS, crossed_table, release


def unequal(x):
    return interval.select_pairs(x)[1]


def bias_controls():
    # Weight a word by its exact probability times 4^12.
    for p in (1, 3):
        mass = defaultdict(Counter)
        for x in product((0, 1), repeat=12):
            mask = tuple(a ^ b for a, b in zip(x[::2], x[1::2]))
            mass[mask][tuple(unequal(x))] += p**sum(x) * (4-p)**(12-sum(x))
        for mask, law in mass.items():
            assert len(law) == 1 << sum(mask) and len(set(law.values())) == 1
        assert sum(sum(c.values()) for c in mass.values()) == 4**12
    print("Both biased laws. All 4,096 words per law and all 64 selection masks checked.")
    repeated = [(0, 1)*6, (1, 0)*6]
    assert len({tuple(unequal(x)) for x in repeated}) == 2
    print("Fair marginals alone gave only two possible retained words out of 64.")


def indistinguishable():
    # c is the full summed contact. w is an extra public sensor bit.
    # A and B have identical joint marginal probabilities in both worlds.
    laws = []
    for leaky in (False, True):
        pub, pairs, split = Counter(), Counter(), defaultdict(Counter)
        for x, y, w in product((0, 1), repeat=3):
            c = x+y
            a = w if c == 1 and leaky else x
            b = c-a
            pub[c, w] += 1
            pairs[a, b] += 1
            if c == 1:
                split[c, w][a] += 1
        laws.append((pub, pairs, sum(max(h.values()) for h in split.values())))
    assert laws[0][:2] == laws[1][:2]
    assert [law[2] for law in laws] == [2, 4]
    print("Identical laws of (sum, sensor) and identical input marginals.")
    print("Best split prediction from that public record was 1/2 in one world and 1 in the other.")


def circuit_control():
    assert Counter(FLAGS) == {0: 96, 1: 32, 2: 128}
    weight = Counter()
    table = crossed_table()
    for word, result in table.items():
        mask, kept = interval.select_pairs(word)
        assert result == (sum(kept) % 2 if all(mask) else None)
        weight[result] += 3**word.count(0)
    assert Counter(table.values()) == {0: 4, 1: 4, None: 56}
    assert weight == {0: 108, 1: 108, None: 3880}
    print("All 64 crossed inputs matched select_pairs and parity.")
    print("Conditional weights out of 4096 for zero, one and rejection = 108, 108, 3880.")


def t4_control():
    """Ask the live link interface to process the existing public fixture."""
    with (ROOT / 'first-difference' / 't4.tsv').open() as f:
        words = [r['word'] for r in DictReader(f, delimiter='\t')]
    assert len(words) == 270
    net = Circuit()
    released = []
    for arm in (words[:180], words[180:]):
        for i in range(0, len(arm), 6):
            pairs = list(zip(arm[i:i+6:2], arm[i+1:i+6:2], strict=True))
            bit, _ = release(net, pairs)
            if bit is not None:
                released.append(bit)
    assert len(released) == 19
    # Consecutive disjoint readings, dropping the one unmatched value.
    n = len(released)//2
    a, b = [observe(sum(value << k for k, value in enumerate(released[j:2*n:2])), n)
            for j in (0, 1)]
    z = counter_word(a, n) + counter_word(b, n)
    split = collect(a, z, False, n)
    assert split == collect(b, z, True, n)
    try:
        pack(split)
    except ValueError as exc:
        assert str(exc) == "too few split observations"
    else:
        raise AssertionError("short public recording accepted")
    print(f"T4. 270 public histories gave 19 direct releases, {n} disjoint pairs,")
    print(f"{len(split)} split values and 0 private bits. A link needs {BITS} splits. Rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    bias_controls()
    indistinguishable()
    circuit_control()
    t4_control()
