"""Finite checks for Counting read sets up to swaps (Python 3.10+).

Use low bits first, with the systematic coordinate at bit zero.
These exhaustive small cases do not test the asymptotic extractors.
"""
from fractions import Fraction
from itertools import product
from math import comb

from check_rank import rank


def subsets(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & s


def coset(a, p):
    return min(a, a ^ p)


def check_observations():
    # One systematic column in four positions. Normalize b0 to zero.
    triples = observations = singles = 0
    for p, q, b in product(range(1, 16, 2), range(1, 16, 2), range(0, 16, 2)):
        for H in range(16):
            if rank([p & H, q & H, b & H]) != 3:
                continue
            triples += 1
            for y in range(0, 16, 2):
                seen, first = set(), set()
                for a, e in product(subsets(H), range(2)):
                    x0 = coset(a ^ (e * y & H), p & H)
                    x1 = coset(a ^ (e * (y ^ b) & H), q & H)
                    assert (x0, x1) not in seen
                    seen.add((x0, x1))
                    first.add(x0)
                assert len(seen) == 4 * len(first)
                observations += len(seen)
                singles += len(first)
    assert triples and observations == 4 * singles
    print(f"Two cosets: {triples} passing triples with hit sets, "
          f"{observations} unique decodings, {singles} first-mode observations")


def swap(x, e):
    # The low nibble is u and the high one is u+p.
    return ((x >> 4) | ((x & 15) << 4)) if e else x


def parity(x):
    return (x & 15) ^ (x >> 4)


def quotient(x, p):
    # Linear reduction modulo the pure shift with systematic bit one.
    return x ^ ((p * 17) if x & 1 else 0)


def test_tree(x, positions):
    root, left, right = positions
    first = (x >> root) & 1
    second = (x >> (right if first else left)) & 1
    return first, second


def check_transport():
    # W = U. A prefix reads first positions on H and partners on D.
    p, q, b = 9, 11, 4
    patterns = triples = matches = 0
    for H in range(16):
        if rank([p & H, q & H, b & H]) != 3:
            continue
        for D in subsets(H):
            if any(int(bool(D & r)) != D.bit_count() for r in (p, q)):
                continue
            J = H | (D << 4)
            assert swap(J, 1) != J
            patterns += 1
            pivot = [(r & H) & -(r & H) for r in (p, q)]
            decoded = {}
            positions = [t for t in range(8) if not J & (1 << t)][:3]
            assert len(positions) == 3
            for y, a, e in product(range(0, 16, 2), subsets(J), range(2)):
                record = []
                for i, (r, off) in enumerate(((p, 0), (q, b))):
                    v = (y ^ off) << 4
                    w = r * 17 if (a ^ swap(v, e)) & pivot[i] else 0
                    z = v ^ w
                    c = a ^ (swap(z, e) & J)
                    assert not c & pivot[i]
                    word = quotient(z, r)
                    assert parity(word) ^ off == y
                    obs = coset((c ^ word) & H, r & H)
                    assert obs == coset((a ^ e * (y ^ off)) & H, r & H)
                    assert (parity(c ^ word) & D) == (parity(a) & D)
                    record.extend([c, word])

                    # Exhaust every preliminary match in the physical cylinder.
                    # All distinct x' must fill the representative cylinder in M.
                    images = set()
                    for x in range(256):
                        if x & swap(J, e) != swap(a, e):
                            continue
                        if parity(x) ^ off ^ y not in (0, r):
                            continue
                        xp = swap(x ^ z, e)
                        assert xp & J == c and parity(xp) in (0, r)
                        assert x == z ^ swap(xp, e)
                        assert quotient(x, r) == word ^ quotient(xp, r)
                        # Coordinate renaming and child changes for a depth-two tree.
                        physical = [t ^ (4 * e) for t in positions]
                        root, left, right = positions
                        bit = lambda t: ((xp ^ swap(z, e)) >> t) & 1
                        got = bit(root), bit(right if bit(root) else left)
                        assert got == test_tree(x, physical)
                        assert xp not in images
                        images.add(xp)
                        matches += 1
                    assert images == {z0 for z0 in range(256)
                                      if z0 & J == c and parity(z0) in (0, r)}
                    assert images
                key = tuple(record)
                assert key not in decoded
                decoded[key] = (swap(J, e), swap(a, e), y)
                triples += 1
    assert patterns and triples and matches
    print(f"Transport: {patterns} patterns, {triples} distinct records, "
          f"{matches} matches with two further queries")


def check_choice():
    # Weight a pattern by its number of physical realizations at density 1/2.
    # Count linear failures with multiplicity before fixing each bit.
    scores = {}
    patterns = [(H, D) for H in range(16) if H.bit_count() >= 3
                for D in subsets(H) if D.bit_count() <= 1]
    for bits in range(512):
        p, q, b = 1 | (bits & 7) * 2, 1 | ((bits >> 3) & 7) * 2, (bits >> 6) * 2
        total = 0
        for H, D in patterns:
            failed = sum(not ((p * a ^ q * c ^ b * e) & H)
                         for a, c, e in product(range(2), repeat=3) if a or c or e)
            assert failed == (1 << (3 - rank([p & H, q & H, b & H]))) - 1
            if D:
                failed += int(not (D & p)) + int(not (D & q))
            total += failed << (H ^ D).bit_count()
        scores[bits] = total
    initial = Fraction(sum(scores.values()), len(scores))
    for j in range(9):
        old = sum(scores.values())
        groups = [{u: v for u, v in scores.items() if u >> j & 1 == f}
                  for f in (0, 1)]
        assert len(groups[0]) == len(groups[1])
        scores = min(groups, key=lambda group: sum(group.values()))
        assert 2 * sum(scores.values()) <= old
    final = next(iter(scores.values()))
    assert final < initial
    print(f"Choice: {len(patterns)} patterns, 512 parameters, "
          f"9 steps, mean witness score {initial} to {final}")


def check_mass():
    blocks = 0
    for J in range(1 << 16):
        lo, hi = J & 255, J >> 8
        orbit = {swap(lo, a) | (swap(hi, c) << 8) for a, c in product(range(2), repeat=2)}
        assert len(orbit) == 1 << (bool(parity(lo)) + bool(parity(hi)))
        blocks += len(orbit) == 4

    accepts = sum(any((parity(x) ^ off ^ y) in (0, p)
                      for p, off in ((9, 0), (11, 4)))
                  for x in range(256) for y in range(0, 16, 2))
    ideal = Fraction(accepts, 256 * 8)
    assert ideal == Fraction(1, 4)
    events = 0
    for d in range(4, 101):
        for w in range(1, d // 2 + 1):
            t = d // w
            count = comb(2 * d, d)
            prob = Fraction(comb(2 * d - 2 * w, d), count)
            joint = Fraction(comb(2 * d - 4 * w, d), count)
            var = t * prob * (1 - prob) + t * (t - 1) * (joint - prob**2)
            assert 0 <= var <= t * prob
            events += 1
    print(f"Orbits: 65536 two-block sets, {blocks} of full orbit size")
    print(f"Full block: ideal acceptance {ideal}, {events} variance bounds")


def check_replay():
    # Key length can vary. Include the i=d term (last reply unused).
    tests = 0
    for d in range(2, 61):
        bound = 2 * sum(Fraction(1 << r, comb(d + r, r)) for r in range(d))
        for key in range(d + 1):
            paths = 1 << (key + d)
            lam = Fraction(paths, comb(2 * d, d))
            p = [1] + [Fraction(1, 1 << (key + i - 1)) for i in range(1, d + 1)] + [0]
            col = paths * sum((p[i] - p[i + 1]) / comb(2 * d - i, d)
                              for i in range(d + 1))
            assert 0 <= col - lam <= bound <= 6
            tests += 1
    print(f"Replay: {tests} exact collision inequalities")


if __name__ == "__main__":
    check_observations()
    check_transport()
    check_choice()
    check_mass()
    check_replay()
