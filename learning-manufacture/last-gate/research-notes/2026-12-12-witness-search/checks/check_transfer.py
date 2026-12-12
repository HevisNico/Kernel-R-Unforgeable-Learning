"""Finite counterexample to inferring mixed transfer from ordinary transfer."""
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def moments(r):
    return sum((a & b) << j for j, (a, b) in
               enumerate(combinations_with_replacement(r, 2)))


def representations(rows):
    # All lifts by a subset of the negatives. The positive is last.
    sums = [0]
    for row in rows[:-1]:
        sums += [u ^ row for u in sums]
    return [i for i, t in enumerate(sums) if t == rows[-1]]


points = list(product(range(2), repeat=4))
raw = [(1, a, b, c, d, a*b ^ c*d) for a, b, c, d in points]
w = [a*c for a, b, c, d in points]
z = [b*d for a, b, c, d in points]
layouts = ((), (w,), (z,), (w, z))
ranks = []
for aux in layouts:
    rows = [moments(r+tuple(v[i] for v in aux)) for i, r in enumerate(raw)]
    lifts = representations(rows)
    assert lifts == ([] if len(aux) == 2 else [32767])
    ranks.append((rank(rows[:-1]), rank(rows)))
print("Moment ranks on N and on all points", ranks)
assert ranks == [(15, 15), (15, 15), (15, 15), (15, 16)]
assert [a & b for a, b in zip(w, z)] == [0]*15+[1]


def raw_rank(aux):
    return rank([sum(v << j for j, v in enumerate(r+tuple(t[i] for t in aux)))
                 for i, r in enumerate(raw[:15])])


gate_ranks = [raw_rank(aux) for aux in ((), (w,), (w, z))]
assert gate_ranks == [6, 7, 8]
print("Negative linear ranks", gate_ranks)
print("Negative subsets per layout", 2**15)
print("Exact final readout checked on all 16 points")
