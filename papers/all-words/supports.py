#!/usr/bin/env python3
"""Check the port switches, signed totals and the two surplus terminals."""

from itertools import product

from active import check

CELL = 60
SLOTS = 6*4*CELL
FULL = (1 << SLOTS)-1


def split(left, right):
    # Identity and the chosen 3-cycle use indices 0 and 1.
    cells = [0]*8 + [left, right, right, right]*4
    return sum(1 << (i*CELL+a) for i, a in enumerate(cells))


def pair(side, l, r):
    active = split(l, r)
    return (active << SLOTS) | FULL if side else (FULL << SLOTS) | active


def switches():
    n = 0
    for side, l, r, a, b in product(range(2), repeat=5):
        if l ^ r ^ a ^ b != 1:
            continue
        w, v = pair(side, l, r), pair(1-side, a, b)
        check(w.bit_count() == v.bit_count() == SLOTS+24, "weight")
        check((w ^ v).bit_count() == 2832, "switch distance")
        check((split(l, r) ^ split(1-l, r)).bit_count() == 8, "face distance")
        n += 1
    print(f"Support changes: {n} odd switches, 2832 ports each. Face changes: 8 ports.")


def code(h, l):
    return 2 if h else l


def difference(edge):
    h, k, l, r = edge
    return (code(h, l)-code(k, r)) % 3


def relocate():
    # The two extra edges have opposite signed differences in the old
    # interior. After moving, their orientations can be chosen separately.
    plus = (0, 0, 1, 0)
    minus = (0, 0, 0, 1)
    check((difference(plus)+difference(minus)) % 3 == 0, "old balance")
    extras = {difference(u)+difference(v) for u, v in product((plus, minus), repeat=2)}
    check({d % 3 for d in extras} == set(range(3)), "orientation range")
    count = 0
    for old, s, t in product(range(3), (-1, 1), (-1, 1)):
        # Each surplus has high pair 0,1. Its free low reading is
        # replaced by a spare coherent zero. Other coherent bits cancel.
        surplus = (s+t)*difference((0, 1, 0, 0))
        choices = [d for d in extras if (old+surplus+d) % 3 != 1]
        check(len(choices) == 2, "new residual total")
        for low, other in product(range(2), repeat=2):
            check(difference((0, 0, low, low)) == 0, "coherent cancellation")
            check(code(1, other) == 2, "terminal")
            count += 1
    print(f"Ternary relocation: {count} totals and coherent readings.")


def flows():
    # Four-cycle with signs +,-,+,-. Enumerate all adjusted demands.
    for p in (2, 3):
        ways = {}
        for z in product(range(p), repeat=4):
            demand = tuple((z[i-1]+z[i]) % p for i in range(4))
            ways[demand] = ways.get(demand, 0)+1
        for b in product(range(p), repeat=4):
            ok = (b[0]-b[1]+b[2]-b[3]) % p == 0
            check(ways.get(b, 0) == p*ok, "cycle total")
        print(f"Cycle mod {p}: {p**4} demands, {len(ways)} feasible.")


if __name__ == "__main__":
    switches()
    relocate()
    flows()
