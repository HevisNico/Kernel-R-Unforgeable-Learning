"""Exact small examples of the unordered continuous-window observation.

Each excursion is marked throughout by its type and local age. We include
elapsed time, discard the absolute position of each clip, and use only
complete clips. Integer lengths here are illustrative, not simulated times.
Python 3.10+ standard library.
"""
from collections import Counter
from itertools import product
from math import fsum, log2


def record(word, width, durations=(2, 3)):
    date = [0]
    for x in word:
        date.append(date[-1]+durations[x])
    assert 0 < width < date[-1]
    clips = Counter()
    for i, x in enumerate(word):
        for j in range(i, len(word)):
            # Relative start u in [0,d_x) and end u+w in excursion j.
            lo = max(0, date[j]-date[i]-width)
            hi = min(durations[x], date[j+1]-date[i]-width)
            if hi > lo:
                clips[(word[i:j+1], lo, hi)] += 1
            if date[j+1] >= date[i+1]+width:
                break
    assert sum((hi-lo)*count for (_, lo, hi), count in clips.items()) == date[-1]-width
    return date[-1], tuple(sorted(clips.items()))


def direct(word, width, durations=(2, 3)):
    # Independent check. All changes of type occur on the unit grid.
    # Within each unit the fractional phase sweeps uniformly over [0,1).
    trace = [(x, age) for x in word for age in range(durations[x])]
    return len(trace), tuple(sorted(Counter(tuple(trace[i:i+width+1])
                     for i in range(len(trace)-width)).items()))


def classes(n, width):
    records, forward, reverse = Counter(), {}, {}
    for word in product((0, 1), repeat=n):
        r, d = record(word, width), direct(word, width)
        assert forward.setdefault(r, d) == d and reverse.setdefault(d, r) == r
        records[r] += 1
    return len(records), max(records.values()), fsum(c*log2(c) for c in records.values())/2**n


def short_profiles(n):
    # Number of ones, first and last type, and number of runs determine
    # pair counts. Each feasible run count has at least one realisation.
    total = 2
    for ones in range(1, n):
        zeros = n-ones
        total += 2*min(ones, zeros)+min(ones, zeros-1)+min(ones-1, zeros)
    assert total == n*(n-1)+2
    return total


def check():
    assert short_profiles(256) == 65282 < 2**16
    print("256 fair choices, short clips: at most 65282 records.")
    for n in range(2, 12):
        assert classes(n, 2)[0] == short_profiles(n)
    for lengths in ((2, 3), (23649, 23699)):
        x, y = (0,0,1,0), (0,1,0,0)
        assert record(x, lengths[0], lengths) == record(y, lengths[0], lengths)
        assert record(x, lengths[0]+1, lengths) != record(y, lengths[0]+1, lengths)
    print("0010 and 0100 agree up to the shorter duration. They split one tick later.")
    print("12 fair choices, durations 2 and 3. Exact classes, rounded entropy.")
    print("Width    Classes    Largest    H(word|record) in bits")
    for w in (1, 2, 3, 4, 6, 8, 10, 12, 16, 20):
        count, largest, entropy = classes(12, w)
        if w <= 2:
            assert count == short_profiles(12)
        print(f"{w:5} {count:10} {largest:10} {entropy:14.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check()
