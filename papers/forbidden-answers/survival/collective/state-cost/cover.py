"""Finite checks for 'Can the encoder choose its own test?'

Run python3 -B cover.py with assertions enabled, Python 3.10 or later.
All exponential searches below use small illustrative parameters.
"""
from itertools import combinations, product
from random import Random


def choose_columns(bad, dimension, k):
    """Minimize the ordinary real potential, here computed with integers."""
    size = 1 << dimension
    counts = [int(x in bad) for x in range(size)]
    shifts = [0]
    for _ in range(k):
        old = sum(1 << c for c in counts)
        options = [sum(1 << (counts[x] + counts[x ^ u]) for x in range(size))
                   for u in range(size)]
        assert sum(options) == old**2
        u = options.index(min(options))
        counts = [counts[x] + counts[x ^ u] for x in range(size)]
        assert size * sum(1 << c for c in counts) <= old**2
        shifts += [v ^ u for v in shifts]
    for x, c in enumerate(counts):
        assert c == sum((x ^ u) in bad for u in shifts)
        # 2^c <= 2^dimension (1 + density)^N
        assert (1 << c) * size**len(shifts) <= size * (size + len(bad))**len(shifts)
    return shifts


def potential():
    tests = translates = 0
    for bits in range(1 << 8):
        bad = {i for i in range(8) if bits >> i & 1}
        for k in range(1, 5):
            choose_columns(bad, 3, k)
            tests += 1
            translates += 8
    print("Potential:", tests, "maps,", translates, "translates")


def books():
    # Two attempts, each of two bits. Exhaust all repeated pairs of shifts.
    trials = 0
    for bad_word in range(4):
        bad = {bad_word}
        shifts = choose_columns({5 * bad_word}, 4, 6)
        attempts = [(r & 3, r >> 2) for r in shifts]
        for proposed in product(range(4), repeat=2):
            successes = 0
            for pair in attempts:
                good = all(any(r not in bad and r ^ v not in bad for r in pair)
                           for v in proposed)
                # Independent check of the union over endpoint choices.
                failure = any(all((r ^ c) in bad for r, c in zip(pair, selected))
                              for v in proposed for selected in product((0, v), repeat=2))
                assert good != failure
                successes += good
            # This toy book contains every pair of words equally often.
            direct = sum(all(any(r != bad_word and r ^ v != bad_word for r in pair)
                             for v in proposed) for pair in product(range(4), repeat=2))
            assert successes == 4 * direct
            trials += len(attempts)
    print("Two attempts:", trials, "joint index and proposal checks")


def effect(listing, width):
    out = 0
    for address, mask in listing:
        out |= mask << (width * address)
    return out


def triple_check():
    # Two one-bit words per block. The encoder has two messages per table.
    # Nine versions suffice for triples from three two-element sets.
    blocks = 9
    words = list(product(range(2), repeat=2))
    marker = [(1, 1)] * blocks
    counts = accepted = hits = 0
    for tags, x, y, seed in product(words, repeat=4):
        r = [tuple(seed[(b + j) % 2] for j in range(2)) for b in range(blocks)]
        s = [tuple(a ^ c for a, c in zip(row, y)) for row in r]

        def message(table, index, guesses):
            listing = [(2 * b + j, table[b][j]) for b in range(blocks) for j in range(2)]
            listing[2 * index:2 * index + 2] = [(2 * index + t, a)
                                                 for t, a in zip(tags, guesses)]
            flag = sum((i + 1) * ((j & 1) ^ a) for i, (j, a) in enumerate(listing)) & 1
            return effect(listing, 1), flag

        versions = []
        for b in range(blocks):
            triples = []
            for bs, cs in product(words, repeat=2):
                sx = tuple(z ^ v for z, v in zip(cs, x))
                triples.append((message(marker, b, bs), message(r, b, cs), message(s, b, sx)))
            versions.append(triples)
        reject = 1
        for first, second in combinations(versions, 2):
            n = sum(p == q for p in first for q in second)
            assert n in (0, 1)
            reject = (reject * (1 - n)) % 3
            counts += len(first) * len(second)
            hits += n
        answer = 1 - reject
        assert answer == (tags[0] != tags[1] and x == tuple(y[j] for j in tags))
        accepted += answer
    print("Three tables:", counts, "guess pairs,", hits, "pair hits,",
          accepted, "of 256 indexed inputs accepted")
    # With all data zero a missing row is invisible without the marker.
    assert effect([(0, 0), (0, 0)], 1) == effect([(0, 0), (1, 0)], 1)
    assert effect([(0, 1), (0, 1)], 1) != effect([(0, 1), (1, 1)], 1)
    print("Control: removing the marker hides repeated zero writes")


def gather_and_compare():
    # Four addresses, two groups, two bits per payload. Place gathered rows
    # at slots depending on their incoming positions and pad to four slots.
    # Exercising the single schedule equations separately is done in wires.py.
    accepted = wrong = cases = 0
    for tags in product(range(4), repeat=4):
        for words in ((0, 1, 2, 3), (3, 0, 0, 2), (0, 0, 0, 0)):
            for change in (-1, 0, 1, 2, 3, 4, 5, 6, 7):
                payload = [words[j] for j in tags]
                if change >= 0:
                    payload[change // 2] ^= 1 << (change % 2)
                result = True
                for group in range(2):
                    positions = [i for i, j in enumerate(tags) if j // 2 == group]
                    if len(positions) != 2:
                        result = False
                        break
                    for bit in (0, 1):
                        incoming = []
                        dummy = 2
                        for i in range(4):
                            if i in positions:
                                incoming.append((tags[i] % 2, (payload[i] >> bit) & 1))
                            else:
                                incoming.append((dummy, 0))
                                dummy += 1
                        target = [(j, words[2 * group + j] >> bit & 1) for j in (0, 1)]
                        target += [(2, 0), (3, 0)]
                        result &= sorted(incoming) == target
                oracle = sorted(tags) == list(range(4)) and all(
                    v == words[j] for j, v in zip(tags, payload))
                wrong += result != oracle
                accepted += result
                cases += 1
    assert not wrong
    print("Gather and pad:", cases, "inputs,", accepted, "accepted, 0 errors")


def prefix_choices():
    trials = 0
    for r in (1, 2, 3):
        length = 1 << r
        for size in range(min(5, length)):
            for entries in product(range(length), repeat=size):
                winners = []
                for key in range(length):
                    valid = True
                    for shift in range(r - 1, -1, -1):
                        counts = [0, 0]
                        for x in entries:
                            if x >> (shift + 1) == key >> (shift + 1):
                                counts[(x >> shift) & 1] += 1
                        if (key >> shift) & 1 != int(counts[1] < counts[0]):
                            valid = False
                            break
                    if valid:
                        winners.append(key)
                assert len(winners) == 1 and winners[0] not in entries
                trials += 1
    print("Missing key:", trials, "lists, one valid path each")


def blocked_example():
    # Four blocks and sixteen possible keys. An active word moves two rows.
    h, k, d = 4, 2, 2
    H, K = 1 << h, 1 << k
    n, w = H * K, h + k
    full = (1 << w) - 1
    marker = (full,) * n

    def encode(records):
        tab = effect(records, w)
        first = tab & full
        key = (first ^ (tab >> (H * w))) & (H - 1)
        flag = (tab >> (2 * H * w)) & 1
        found = any(2 * H < j <= 2 * H + d and (x & (H - 1)) == key
                    for j, x in records)
        hot = first < H and flag and found
        selected = next((b for b in range(K) if records[b * H][0] % H), None)
        if hot and selected is not None:
            code = (1 << (n * w)) | (selected << h) | tab
        else:
            code = tab
        recovered = code & ((1 << (n * w)) - 1)
        if code >> (n * w):
            recovered &= ~((K - 1) << h)
        assert recovered == tab
        return code

    def changed(table, b):
        rows = list(enumerate(table))
        i = b * H
        rows[i], rows[i + 1] = rows[i + 1], rows[i]
        return encode(rows)

    missing_patterns = [s for j in range(d + 1) for s in combinations(range(H), j)]
    cancellations = evaluations = 0
    for missing in missing_patterns:
        payload = [0] * H
        if missing:
            payload[0] = 1
            payload[1:d + 1] = [missing[i % len(missing)] for i in range(d)]
        votes = []
        for u in range(H):
            r = [u] + [0] * (n - 1)
            s = [x ^ y for x, y in zip(r, payload * K)]
            triples = [(changed(marker, b), changed(r, b), changed(s, b)) for b in range(K)]
            hit = len(set(triples)) < K
            assert hit == (u not in missing)
            votes.append(hit)
            evaluations += 1
        assert sum(votes) * 8 >= 7 * H
        assert any(votes[:d + 1])
        cancellations += sum(votes * 4) % 3 == 0
    assert cancellations == H
    print("Blocked example:", len(missing_patterns), "patterns,", evaluations,
          "key checks,", cancellations, "zero sums modulo 3")
    # Check every squarefree coefficient of the putative answer minus one.
    low = {}
    for ones in missing_patterns:
        lower = sum(low[s] for j in range(len(ones)) for s in combinations(ones, j))
        low[ones] = -lower % 3
    assert not any(low.values()) and (sum(low.values()) + 1) % 3 != 0
    print("Degree control:", len(low), "forced zero coefficients through degree", d)
    # Exactness does not depend on order or address validity in the decoder.
    rng = Random(865)
    for _ in range(512):
        listing = [(rng.randrange(n), rng.randrange(full + 1)) for _ in range(n)]
        listing[0:4] = [(1, 0), (2 * H, 1), (2 * H + 1, 0), (2 * H + 1, 3)]
        encode(listing)
    print("Repeated-address control: 512 lists decoded")


if __name__ == "__main__":
    assert __debug__
    potential()
    books()
    triple_check()
    gather_and_compare()
    blocked_example()
    prefix_choices()

