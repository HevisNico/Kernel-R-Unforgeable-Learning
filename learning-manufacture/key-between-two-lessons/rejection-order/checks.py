"""Finite checks for the rejection-order note. Python 3.10+, standard library."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import prod
from fractions import Fraction as F

from guards import encode, decode, ShortSample

if not __debug__:
    raise RuntimeError("Enable assertions")


def flip_test():
    # 0,1 label accepted bits. 2,3 label public rejections 0,2.
    letters = ((0, 0), (1, 1), (0, 1), (1, 0))

    def mass(path, s, t):
        a, b = zip(*(letters[i] for i in path))
        return prod((s if a[i] == a[i+1] else 10-s) *
                    (t if b[i] == b[i+1] else 10-t) for i in range(len(path)-1))

    table = [[mass((2+d, 3-d, x, 1-x), 9, 1) for x in (0, 1)] for d in (0, 1)]
    assert table == [[81, 6561], [6561, 81]]
    # Equal memories can separate the two records while leaving a biased coin.
    bias = [mass((2+d, 3-d, 2), 9, 9) for d in (0, 1)]
    assert bias == [1, 81]
    print("PASS  Original order. Relative masses [[1,81],[81,1]], best guess 81/82")
    print("PASS  Matched memories. Odds 1:81 for one orientation given an odd tail")


def classification():
    # Integer log weights on three spins. The constant and singleton fields
    # cancel in every rectangular difference and are omitted.
    subsets = (3, 5, 6, 7)
    def energy(coef):
        return [sum(c * (-1)**((u & j).bit_count()) for j, c in zip(subsets, coef))
                for u in range(8)]
    all_f = {a: energy(a) for a in product((-1, 0, 1), repeat=4)}
    ok = 0
    for a, f in all_f.items():
        for b, g in all_f.items():
            # m marks rejects. Independence is additive separability of log mass.
            def separates(m):
                h = [f[s]+g[s ^ m] for s in range(8)]
                return all(h[s]+h[0] == h[s & m]+h[s & ~m] for s in range(8))
            actual = all(separates(m) for m in range(8))
            predicted = a[:3] == b[:3] and a[3] == b[3] == 0
            assert actual == predicted
            ok += actual
    assert ok == 27
    print("PASS  Independence on every mask. Exactly 27 of 6,561 pairs of log laws")


def fixed_weight():
    # A private 1 may occupy any of three positions. Two unequal reject pairs
    # can each flip. Check separability for every binary 3-by-4 interaction.
    passed = 0
    for entries in product((0, 1), repeat=12):
        rows = [entries[4*i:4*i+4] for i in range(3)]
        def val(i, d, e):
            return sum((1 if j == i else -1)*(r[0]*d-r[1]*d+r[2]*e-r[3]*e)
                       for j, r in enumerate(rows))
        vals = [[val(i, d, e) for d, e in product((-1, 1), repeat=2)] for i in range(3)]
        actual = all(row[k]+vals[0][0] == row[0]+vals[0][k]
                     for row in vals for k in range(4))
        predicted = len({(a-b, c-d) for a, b, c, d in rows}) == 1
        assert actual == predicted
        passed += actual
    print(f"PASS  Fixed weight and paired order criterion. {passed} of 4,096 matrices separate")


def local_ratios():
    # Path masses at the reference biases, with copy or fresh transitions.
    letters = ((0, 0), (1, 1), (0, 1), (1, 0))

    def mass(path, matched):
        a, b = zip(*(letters[i] for i in path))
        def endpoint(bits, prior, d):
            z = prior[bits[0]]
            for old, new in zip(bits, bits[1:]):
                z *= (d-1)*prior[new]+4*(old == new) if d else prior[new]
            return z
        return (endpoint(a, (3,1), 128 if matched else 64)
                * endpoint(b, (1,3), 128 if matched else 0))

    a, b, c, d = (mass((2+i, 3-i, j, 1-j), False)
                  for i, j in product(range(2), repeat=2))
    assert F(a*d, b*c) == F(11907, 12931)
    lam = F(131*385, 3*127**2)
    limits = (F(67,63)**4, lam**4)
    count = 0
    for path in product(range(4), repeat=6):
        rej = [i for i, z in enumerate(path) if z >= 2]
        changes = []
        for i, j in zip(rej, rej[1:]):
            if path[i] != path[j]:
                changes.append((i, j, True))
        for i in range(len(path)):
            for j in range(i):
                if {path[i],path[j]} == {0, 1}:
                    changes.append((i, j, False))
        for i, j, public in changes:
            other = list(path)
            other[i], other[j] = other[j], other[i]
            for matched in ((True,) if public else (False, True)):
                ratio = F(mass(path, matched), mass(other, matched))
                assert ratio <= (lam**2 if public else limits[matched])
                count += 1
    print("PASS  Original asymmetric 4-block odds ratio 11907/12931")
    print(f"PASS  {count:,} local path ratio checks at the two specified copy rates")


def exhaustive(n=9):
    # Positive four-state Markov laws with equal row sums. Work with integers.
    start = (1, 2, 3, 4)
    p = ((9, 2, 1, 4), (3, 5, 7, 1), (2, 1, 9, 4), (5, 3, 2, 6))
    q = ((1, 2, 5, 8), (6, 1, 8, 1), (5, 6, 4, 1), (1, 4, 8, 3))
    assert {sum(row) for row in p+q} == {16}
    seen = defaultdict(lambda: defaultdict(dict))

    @lru_cache(None)
    def public(k, t):
        rec = {0: (k, t)}
        v = encode(rec, n)
        assert decode(v.frame, v.value, n) == rec
        return v

    paths, checked, joint, drifting, tails = 0, 0, 0, 0, 0
    for path in product(range(4), repeat=n):
        keep = two = hidden = 0
        for i, z in enumerate(path):
            if z < 2:
                keep |= 1 << i
                hidden |= z << i
            elif z == 3:
                two |= 1 << i
        paths += 1
        c = public(keep, two)
        if c.total < 2:
            continue
        a = b = start[path[0]]
        for j, (u, v) in enumerate(zip(path, path[1:])):
            a *= p[u][v]
            b *= (p if j < 4 else q)[u][v]
        row = seen[c.frame, c.total][hidden]
        assert c.value not in row
        row[c.value] = (a, b)

    for (frame, total), rows in seen.items():
        base = next(iter(rows.values()))
        if len(rows) > 1:
            joint += 1
            drifting += len({b for a, b in base.values()}) > 1
        for row in rows.values():
            assert set(row) == set(range(total))
            # Homogeneous path weights are equal in every orbit.
            assert len({a for a, b in row.values()}) == 1
            # A fixed inhomogeneous kernel still separates, but can bias the rank.
            assert all(row[i][1]*base[0][1] == base[i][1]*row[0][1]
                       for i in range(total))
            checked += len(row)
        for width in range(1, total.bit_length()):
            by_quotient = defaultdict(set)
            dropped = 0
            for index in range(total):
                rec = decode(frame, index, n)
                try:
                    bitstring, high = encode(rec, n).split(width, 0)
                except ShortSample:
                    dropped += 1
                else:
                    by_quotient[high].add(bitstring)
            assert dropped == total % (1 << width)
            assert len(by_quotient) == total >> width
            assert all(len(words) == 1 << width for words in by_quotient.values())
            tails += dropped
    assert joint and drifting and tails
    assert paths == 4**n and public.cache_info().currsize == 3**n
    print(f"PASS  {paths:,} histories, {3**n:,} public records, all round trips exact")
    print(f"PASS  {checked:,} histories in nontrivial orbits, {joint:,} frames with hidden variation")
    print(f"PASS  Drifting transition test. {drifting:,} of those frames have a biased independent rank")
    print(f"PASS  Dyadic truncation. {tails:,} dropped ranks across all frame-width tests")

    # An order-two source can see a private sign two steps from a centre.
    # States in positions 2..6 are R0,Rd,R0,R(1-d),R0, positions 1 and
    # 0 are hidden. Give R2 extra weight after A1 two time steps earlier.
    def second(x, d):
        path = (1-x, x, 2, 2+d, 2, 3-d, 2)
        return prod((1, 1, 1, 5)[path[j]] if path[j-2] == 1 else 2
                    for j in range(2, 7))
    c0, c1 = (encode({0: (3, 1 << j)}, 7) for j in (3, 5))
    assert c0.frame == c1.frame and c0.total == 2 and c0.value != c1.value
    assert second(0, 0)*second(1, 1) != second(1, 0)*second(0, 1)
    print("PASS  Negative control. A two-step dependence defeats one-step guards")


if __name__ == "__main__":
    flip_test()
    classification()
    fixed_weight()
    local_ratios()
    exhaustive()
