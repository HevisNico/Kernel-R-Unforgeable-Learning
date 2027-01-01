#!/usr/bin/env python3
"""Check the score and simulation at the minimum inversion budget.

The threshold stage is tested on full integer ranges. A small adjacent
sorting network checks the reverse-comparator identity independently.
"""

from itertools import product


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def rank_bits(score, d, unit):
    # The predicate R >= i is [score >= (i-1)*unit+1] for i>0.
    # Split the prefix of R in binary. Exactly one prefix flag is true.
    prefixes = [True]
    for j in reversed(range(d.bit_length())):
        branches = [((2*a+1) << j) for a in range(len(prefixes))]
        bit = any(flag and score >= (i-1)*unit+1
                  for flag, i in zip(prefixes, branches))
        comp = not bit
        prefixes = [v for flag in prefixes for v in (flag and comp, flag and bit)]
    check(sum(prefixes) == 1, "prefix decoding")
    return prefixes


def threshold_checks():
    check(2*233+3*2 == 236*2 == 472, "lesson scores")
    count = 0
    for lines in (4, 8, 12, 16, 20):
        d = lines + 3*lines//4
        total = (2*233 + 180*2)*lines
        check(total == d*472, "total score")
        for score in range(total+1):
            flags = rank_bits(score, d, 472)
            level = flags.index(True)
            check(level == (score+471)//472, "ceiling")
            good = any(a and score >= i*472 for i, a in enumerate(flags))
            check(good == (score % 472 == 0), "integral level")
            if good:
                for i in range(1, total+1):
                    check((level <= (i-1)//472) == (score < i), "sorted complement")
            count += 1
    print(f"Score and prefix tests: {count} cases. All integral levels give the full sorted complement.")


def inverter(bits):
    a = list(bits)
    trace = []
    for end in reversed(range(1, len(a))):
        for i in range(end):
            x, y = a[i:i+2]
            trace.append((i, x, y))
            a[i:i+2] = [x or y, x and y]
    check(a == sorted(bits, reverse=True), "order")
    neg = [i >= sum(bits) for i in range(len(a))]
    for i, x, y in reversed(trace):
        high, low = neg[i:i+2]
        neg[i:i+2] = [high or (y and low), high or (x and low)]
    check(neg == [not x for x in bits], "input complements")


if __name__ == "__main__":
    threshold_checks()
    count = 0
    for n in range(1, 11):
        for bits in product((False, True), repeat=n):
            inverter(bits)
            count += 1
    print(f"Reversed sorting network: {count} inputs through ten wires.")
