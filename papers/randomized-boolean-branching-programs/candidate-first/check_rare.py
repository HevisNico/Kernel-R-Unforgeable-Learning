"""Finite checks for rare.tex, using small permutations outside the asymptotic range."""

from fractions import Fraction
from functools import lru_cache
from itertools import product


def bit(x, j):
    return x >> j & 1


@lru_cache(None)
def query_masks(n):
    return [sum(1 << x for x in range(1 << n) if bit(x, j)) for j in range(n)]


def potential(n, depth, leaf):
    # Represent each face by its membership bit mask. The same face may
    # occur in many different trees, in any order of queries.
    masks = query_masks(n)

    @lru_cache(None)
    def visit(face, unused):
        if unused.bit_count() == n - depth:
            return leaf(face)
        best = None
        left = unused
        while left:
            pivot = left & -left
            yes = face & masks[pivot.bit_length() - 1]
            score = visit(yes, unused ^ pivot) + visit(face ^ yes, unused ^ pivot)
            if best is None or score > best:
                best = score
            left ^= pivot
        return best
    result = visit((1 << (1 << n)) - 1, (1 << n) - 1)
    visit.cache_clear()
    return result


def trees():
    # Four bits, two reads and four outputs. The two second addresses
    # are chosen separately. Enumerate even the suboptimal leaf labels.
    xs = tuple(range(16))
    masks = []
    for first in range(4):
        remaining = set(range(4)) - {first}
        for second in product(remaining, repeat=2):
            for labels in range(16):
                accepted = []
                for x in xs:
                    h = bit(x, first)
                    if bit(labels, 2*h + bit(x, second[h])):
                        accepted.append(x)
                masks.append(accepted)
    perm = [(7*x + 5) % 16 for x in xs]
    assert len(set(perm)) == len(xs)
    tests = 0
    for table in product(range(2), repeat=4):
        out = [(z >> 2) ^ table[z & 3] for z in perm]
        for target in range(4):
            def count(face):
                return sum(out[x] == target for x in face)
            best = max(len(row) - 4*count(row) for row in masks)
            subset = sum(1 << x for x in xs if out[x] == target)
            root = potential(4, 2, lambda face: max(0, 1 - (face & subset).bit_count()))
            assert best == 4*root
            tests += len(masks)
    print(f"Potentials: {len(masks)} labelled trees per target, {tests} comparisons")


# Ten bits, k=5, r=1, j=4, M=a=2, N=16, q=2, L0=4, mu=4.
# The least significant bit of R is the parity of input bits 0 and 1.
def phi(x):
    w = ((x >> 1)*197 + 85) % 512
    w ^= w >> 4
    return w >> 7, (w >> 5) & 3, (w >> 1) & 15, 2*(w & 1) + (bit(x, 0) ^ bit(x, 1))


def inverse(v):
    y, g, i, r = v
    w = (y << 7) + (g << 5) + (i << 1) + (r >> 1)
    w ^= w >> 4
    w ^= w >> 8
    u = ((w - 85)*pow(197, -1, 512)) % 512
    return 2*u + ((r ^ u) & 1)


def prescription(rho, sigma, i):
    # Only the first bit (here bit zero) matters at the first eight addresses.
    return (i*(1 + sigma) + 3*rho + (i & sigma).bit_count() + sigma) % 4


def assignment(rho, t):
    return 3*rho + 4*t


def in_faces(x):
    return bit(x, 0) == bit(x, 1) and not bit(x, 3)


def patch(x, p):
    assert in_faces(x)
    rho, t = bit(x, 1), bit(x, 2)
    y, i, last = x >> 8, (x >> 5) & 7, bit(x, 4)
    sigma = y >> (2-p)
    first = t ^ (prescription(rho, sigma, i) & 1)
    return y, first + 2*last, i, 1 + 2*rho


def unpatch(v, p):
    y, g, i, r = v
    assert r & 1 and i < 8
    rho = r >> 1
    t = (g ^ prescription(rho, y >> (2-p), i)) & 1
    return (y << 8) | (i << 5) | ((g >> 1) << 4) | assignment(rho, t)


def exchange(v, p):
    if v[3] & 1 and v[2] < 8:
        return phi(unpatch(v, p))
    x = inverse(v)
    return patch(x, p) if in_faces(x) else v


def table_output(mapping, table):
    return [4*y + (g ^ table[i]) for y, g, i, r in mapping]


def advantage(out):
    total = 0
    for target in range(16):
        subset = sum(1 << x for x, y in enumerate(out) if y == target)
        total += potential(10, 5, lambda face: max(0, 2 - (face & subset).bit_count()))
    return Fraction(total, 1024)


def loss_of_tags(mapping):
    # Counts in units of mu_* over all candidates and compatible prefixes.
    total = 0
    for y in range(4):
        cells = [0]*64
        for x, (f, g, i, r) in enumerate(mapping):
            if f == y:
                cells[4*i + g] |= 1 << x
        total += potential(10, 4, lambda face: 16 - sum(bool(face & cell) for cell in cells))
    return Fraction(total, 1024)


def swaps():
    xs = range(1024)
    old = [phi(x) for x in xs]
    assert all(inverse(old[x]) == x for x in xs)
    base = loss_of_tags(old)
    inversions = failures = changed = 0
    for p in (0, 1, 2):
        new = [exchange(v, p) for v in old]
        assert len(set(new)) == 1024
        for x in xs:
            assert exchange(new[x], p) == old[x]
            assert inverse(exchange(new[x], p)) == x
            inversions += 1
        changed += sum(v != w for v, w in zip(old, new))
        assert sum(v != w for v, w in zip(old, new)) == 512
        assert abs(loss_of_tags(new) - base) <= Fraction(1, 2)
        for rho, sigma in product(range(2), range(1 << p)):
            for y, z in product(range(4), repeat=2):
                if y >> (2-p) != sigma:
                    continue
                j = assignment(rho, 1 ^ (z & 1))
                points = [new[x] for x in xs if x & 15 == j and new[x][0] == y]
                rows = [{g for _, g, addr, r in points if addr == i} for i in range(16)]
                assert sum(map(len, rows)) == len(points) == 16
                # Both choices of the other bit miss the row independently
                # at each address. This covers all free table completions.
                for i, row in enumerate(rows):
                    if i < 8:
                        assert len(row) == 2
                        assert all((prescription(rho, sigma, i) ^ extra ^ z) not in row
                                   for extra in (0, 2))
                    else:
                        assert not row
                failures += 1
    print(f"Exchange: {inversions} inversions, {changed} changed images, "
          f"{failures} zero-hit rows with benchmark 4")


def corrections():
    # Keep one common starting table and alter only the prescribed bit.
    old = [phi(x) for x in range(1024)]
    new = [exchange(v, 0) for v in old]
    start = [(i*i + (i >> 2) + 1) & 3 for i in range(16)]
    initial = table_output(old, start)
    base = advantage(initial)
    gaps = []
    for rho in range(2):
        table = start[:]
        for i in range(8):
            table[i] = (table[i] & 2) ^ (prescription(rho, 0, i) & 1)
        corrected = table_output(old, table)
        final = table_output(new, table)
        gaps.append(advantage(final))
        dist = Fraction(sum(a != b for a, b in zip(initial, corrected)), 1024)
        assert dist == Fraction(sum(u != v for u, v in zip(start, table)), 16)
        assert dist <= Fraction(1, 2)
        coupling = Fraction(sum(a != b for a, b in zip(initial, final)), 1024)
        assert abs(gaps[-1] - base) <= coupling <= dist + Fraction(1, 2)
    print(f"Adaptive: starting gap {base}, corrected gaps {gaps[0]} and {gaps[1]}")


if __name__ == "__main__":
    trees()
    swaps()
    corrections()
