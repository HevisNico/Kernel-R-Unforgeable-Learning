#!/usr/bin/env python3
"""Independent finite checks for the all-padding-one variant of FischPoly.

Python 3.10+ and the standard library. Run with assertions enabled.
The small layout test exercises definitions outside the hardness range.
The size examples use the actual least primes in the stated intervals.
"""
from functools import cache
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are active.")


@cache
def graph_masks(q, u):
    """Rows x = 0,...,q-1, with the column index varying fastest."""
    return tuple(
        sum(1 << (x*q + sum(a * x**i for i, a in enumerate(c)) % q)
            for x in range(q))
        for c in product(range(q), repeat=u)
    )


def poly(q, u, bits):
    return any(bits & g == g for g in graph_masks(q, u))


def read_bank(data, q, u, order):
    """Read each selected block in its own order, ignoring the unused suffix."""
    blocks = len(order) // (q*q)
    for j in range(blocks):
        start = j*q*q
        y = sum(((data >> order[start+i]) & 1) << i for i in range(q*q))
        if poly(q, u, y):
            return True
    return False


def direct_terms(q, u, order):
    """Construct minimal terms by mapping individual graph cells directly."""
    return tuple(
        sum(1 << order[j*q*q + i] for i in range(q*q) if g >> i & 1)
        for j in range(len(order)//(q*q)) for g in graph_masks(q, u)
    )


def check_cube():
    # The prime intervals would make even one full truth table too large.
    # This toy plan has two copies of a scale with different layouts.
    p, t = 5, 2
    m = (p*p).bit_length() + 1
    n = 2**m - 1
    padding = n - p*p
    cutoff = 2**(m-1) - 3
    assert (n, padding, cutoff) == (63, 38, 29)
    assert padding - 1 > cutoff
    capacity = p*p - 2*p
    specs = [(2, 1), (2, 2), (3, 1), (3, 2), (2, 1)]
    # Independent injections into the same 15 cells. Extra cells are ignored.
    orders = [tuple((a*x+b) % capacity for x in range(capacity))
              for a, b in [(1, 0), (2, 3), (4, 1), (7, 6), (11, 12)]]
    assert all(len(set(order)) == capacity for order in orders)
    terms = [direct_terms(q, u, order) for (q, u), order in zip(specs, orders)]
    # Bit j of a 32-bit word corresponds to row-0 assignment j.
    all_rows = (1 << (1 << p)) - 1
    first = [sum(1 << row for row in range(1 << p) if row >> j & 1)
             for j in range(p)]
    # Index the base polynomial tests by the single selector cell they require.
    by_tag = [[] for _ in range(p)]
    for graph in graph_masks(p, t):
        a = (graph & 31).bit_length() - 1
        b = ((graph >> p) & 31).bit_length() - 1
        by_tag[b].append((graph >> (2*p), first[a]))
    changed = matrices = selections = 0
    for data in range(1 << capacity):
        live = 0
        for i, ((q, u), order) in enumerate(zip(specs, orders)):
            result = read_bank(data, q, u, order)
            assert result == any(data & g == g for g in terms[i])
            live |= int(result) << i
            selections += 1
        partial = [0]*p
        for i, reqs in enumerate(by_tag):
            for mask, affected in reqs:
                if mask & data == mask:
                    partial[i] |= affected
        base = [0] * (1 << p)
        for tags in range(1 << p):
            if tags:
                low = tags & -tags
                base[tags] = base[tags ^ low] | partial[low.bit_length()-1]
            assert not base[tags] & 1  # Empty row 0 disables the base.
            patched = all_rows if tags & live else base[tags]
            assert patched & base[tags] == base[tags]
            if tags.bit_count() == 1:
                assert bool(patched & 1) == bool(live & tags)
            changed += (patched ^ base[tags]).bit_count()
            matrices += 1 << p
    # Compare the base bit-slicing against direct evaluation for every
    # assignment of the first two rows on five representative payloads.
    for data in [0, 1, 0x5555, 0x2AAA, 0x7FFF]:
        for tags in range(32):
            table = 0
            for i, reqs in enumerate(by_tag):
                if tags >> i & 1:
                    for mask, affected in reqs:
                        if mask & data == mask:
                            table |= affected
            for row in range(32):
                assert bool(table >> row & 1) == poly(p, t, (data << 10) | (tags << 5) | row)
    assert matrices == 2**25 and selections == 5 * 2**15
    assert 0 < changed < matrices and changed * 2**padding < 2**n
    print(f"Toy cube: {matrices:,} matrices, {selections:,} single-selector tests")
    print(f"Changed inputs: {changed:,} of 2^{n}, all with {padding} padding ones")


def check_projections():
    """Enumerate all descending traces on five NOTs after the parity bound."""
    r = 5
    levels = 2**(r-1) + 1
    total = 0
    # Reuse the image and the transition count of each shorter suffix.
    for probe in range(1 << r):
        h = probe.bit_count()
        images = [0] * (1 << levels)
        flips = [0] * (1 << levels)
        for code in range(1, 1 << levels):
            value = code.bit_length() - 1
            rest = code ^ (1 << value)
            images[code] = images[rest] | (1 << (value & probe))
            flips[code] = flips[rest]
            if rest:
                flips[code] += ((value ^ (rest.bit_length()-1)) & probe).bit_count()
            patterns = images[code].bit_count()
            assert code.bit_count() <= patterns * 2**(r-h)
            assert patterns <= 1 + flips[code]
            total += 1
    assert total == 2**r * (2**levels - 1)
    print(f"All {total:,} trace and gate-subset pairs passed")


def small_sets(h, d):
    return sum(comb(h, i) for i in range(d))


@cache
def countdown_masks(r, code):
    """Bit m records a full subtree branching on exactly the positions of m."""
    if r == 0:
        return int(code != 0)
    half = 1 << (r-1)
    left = countdown_masks(r-1, code >> half)
    right = countdown_masks(r-1, code & ((1 << half)-1))
    return (left | right) | ((left & right) << half)


def check_countdowns():
    """Compare the recursion with an exhaustive search over subsequences."""
    r = 4
    words = 1 << r
    count = 1 << words
    direct = [0]*count
    for sub in range(1, count):
        # A first difference in the full order has to be in the mask.
        seq = [x for x in reversed(range(words)) if sub >> x & 1]
        mask = 0
        for a, b in zip(seq, seq[1:]):
            mask |= 1 << ((a ^ b).bit_length()-1)
        if len(seq) == 1 << mask.bit_count():
            assert [v & mask for v in seq] == [
                v for v in reversed(range(words)) if v & mask == v
            ]
            # Even non-adjacent words have their first difference in the mask.
            assert all(mask >> ((a ^ b).bit_length()-1) & 1
                       for i, a in enumerate(seq) for b in seq[i+1:])
            direct[sub] = 1 << mask
    # Propagate each witness to every family containing it.
    for i in range(words):
        flag = 1 << i
        for code in range(count):
            if code & flag:
                direct[code] |= direct[code ^ flag]
    for code, masks in enumerate(direct):
        assert masks == countdown_masks(r, code)
        assert masks.bit_count() == code.bit_count()
        # The number of masks ending at each gate equals the number
        # of times it leads a transition of the original sequence.
        seq = [x for x in reversed(range(words)) if code >> x & 1]
        starts = [(a ^ b).bit_length()-1 for a, b in zip(seq, seq[1:])]
        for j in range(r):
            last = sum((masks >> m) & 1 for m in range(1, words)
                       if (m & -m) == 1 << j)
            assert last == starts.count(j)
        for probe in range(words):
            inside = sum((masks >> m) & 1 for m in range(words) if m & probe == m)
            assert code.bit_count() <= inside * (1 << (r-probe.bit_count()))
    # With just 10 and 01 the low bit varies but cannot lead a transition.
    assert countdown_masks(2, 0b0110) == (1 << 0) | (1 << 2)
    print(f"All {count:,} countdown families and {count*words:,} group bounds passed")


def check_shattering():
    """Compute every projection of every family on four gates."""
    r = 4
    word_count = 1 << r
    count = 1 << word_count
    # subcubes[code] stores the bit mask of shattered coordinate sets.
    subcubes = [0] * count
    for probe in range(word_count):
        complete = 1 << probe.bit_count()
        images = [0] * count
        for code in range(1, count):
            x = code.bit_length() - 1
            rest = code ^ (1 << x)
            images[code] = images[rest] | (1 << (x & probe))
            if images[code].bit_count() == complete:
                subcubes[code] |= 1 << probe
    for code, shattered in enumerate(subcubes):
        assert shattered.bit_count() >= code.bit_count()
        for d in range(r+1):
            if code.bit_count() > small_sets(r, d):
                assert any(shattered >> p & 1 and p.bit_count() == d
                           for p in range(word_count))
    for d in range(1, r+1):
        tight = sum(1 << x for x in range(word_count) if x.bit_count() < d)
        assert tight.bit_count() == small_sets(r, d)
        assert subcubes[tight] == tight
    print(f"All {count:,} word families on four positions passed")


@cache
def modulus(u):
    """Trial division gives exact least primes for all examples below."""
    lower = 64 * u**2 * u.bit_length()
    for q in range(lower+1, 2*lower+1, 2):
        if all(q % v for v in range(3, isqrt(q)+1, 2)):
            return q
    raise AssertionError("Prime interval exhausted")


def target(S):
    return ((2*S).bit_length() - 1)//3 + 2


def check_bounds():
    # A larger dyadic member projects onto every smaller seed in this range.
    for u in range(2, 513):
        d = 1 << (2*u-1).bit_length()
        assert 2*u <= d < 4*u
        p, q = modulus(d), modulus(u)
        assert p > 2*q and q*q <= p*p - 2*p and u-2 < p
    # Test the rounded finite inequality, including empty and one-copy cases.
    cases = 0
    for p in range(4, 101):
        B = 1 << ((p*p).bit_length() - 1)
        for q in range(1, p+4):
            K = (p*p-2*p)//(q*q)
            assert 2*B < (K+1)*4*q*q
            for g in range(B.bit_length()+2):
                if K * 2**g <= B:
                    assert min(2**g, B) <= 4*q*q
                cases += 1
    print(f"511 dyadic projections, {cases:,} rounded capacity tests")
    for t in (64, 256, 1024, 4096, 16384, 65536):
        p = modulus(t)
        m = (p*p).bit_length() + 1
        B, n = 2**(m-2), 2**m - 1
        S = n*n
        u = target(S)
        assert 8**u > 2*S and u-2 < p
        q = modulus(u)
        K = (p*p-2*p)//(q*q)
        assert 1 <= K <= B
        g = (B//K).bit_length()-1
        assert K * 2**g <= B < K * 2**(g+1)
        assert 2**g <= 4*q*q <= 65536 * u**4 * u.bit_length()**2
        varying = K.bit_length()  # ceil(log2(K+1))
        shattered = max(d for d in range(m) if small_sets(m-1, d) < K+1)
        assert small_sets(m-1, shattered) <= K < small_sets(m-1, shattered+1)
        print(f"t={t:5}, p={p:14,}, m={m}, u={u:2}, q={q:9,}, "
              f"K={K:16,}, G<={g}, varying>={varying}, shattered>={shattered}")


if __name__ == "__main__":
    check_cube()
    check_projections()
    check_shattering()
    check_countdowns()
    check_bounds()
    print("All scale checks passed.")
