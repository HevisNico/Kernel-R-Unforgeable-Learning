#!/usr/bin/env python3
"""Finite checks for cut concentration and routing. Python 3.10+, standard library.

The small hosts below use binary lines over cyclic groups, with two
incidences per variable. They test the local argument, not the specific
3-uniform, 4-regular host or an asymptotic estimate.
"""

from collections import Counter, defaultdict
from itertools import product


def check(ok, where):
    if not ok:
        raise AssertionError(where)


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def union(parts):
    result = 0
    for part in parts:
        check(not result & part, "overlapping lessons")
        result |= part
    return result


class Ring:
    """Line j uses variables j and j+1. A variable omits one common value."""

    def __init__(self, m, q):
        self.m = m
        self.q = q
        self.block = 2 + 2*q
        self.n = m * self.block
        self.full = (1 << self.n) - 1
        self.ctrl = [1 << (j*self.block) for j in range(m)]
        self.cells = {}
        self.lessons = []
        for j, a in enumerate(self.ctrl):
            u, v = j, (j+1) % m
            self.cells[j, u] = [a << (2+t) for t in range(q)]
            self.cells[j, v] = [a << (2+q+t) for t in range(q)]
            self.lessons.append([0] + [
                a | (a << 1) | self.cells[j, u][t] | self.cells[j, v][-t % q]
                for t in range(q)
            ])
        for v in range(m):
            self.lessons.append([0] + [
                sum(self.cells[j, v][t] for j in self.incident(v)
                    for t in range(q) if t != omitted)
                for omitted in range(q)
            ])

        self.accept = {}
        self.packing_count = 0
        for packing in product(*self.lessons):
            w = 0
            for z in packing:
                if z & w:
                    break
                w |= z
            else:
                self.packing_count += 1
                self.accept.setdefault(w, packing)
        self.columns = [self.syndrome(1 << i) for i in range(self.n)]
        check(all(any(col) for col in self.columns), "zero column")
        check(all(not any(self.syndrome(x)) for x in self.accept), "kernel")
        check(not any((x ^ (1 << i)) in self.accept
                      for x in self.accept for i in range(self.n)), "isolation")

    def incident(self, v):
        return v, (v-1) % self.m

    def star(self, site):
        if site < self.m:
            return site, self.m+site, self.m+(site+1) % self.m
        return (site,) + self.incident(site-self.m)

    def syndrome(self, w):
        def difference(j, v):
            return (sum(self.cells[j, v]) & w).bit_count() - int(bool(self.ctrl[j] & w))

        controls = [int(bool(w & a))-int(bool(w & (a << 1))) for a in self.ctrl]
        counts = [difference(v, v)-difference((v-1) % self.m, v)
                  for v in range(self.m)]
        return tuple(controls + counts)

    def split(self, site, mask):
        for lesson in self.lessons[site][1:]:
            fragment = lesson & mask
            if fragment and fragment != lesson:
                value = self.syndrome(fragment)
                check(any(value), "undetected split")
                row = next(i for i, t in enumerate(value) if t)
                return lesson, row
        return None


def cuts():
    # The two lines use the same unordered pair with opposite argument orders.
    host = Ring(2, 2)
    tested = 0
    peak = 0
    for mask in range(1, host.full):
        check(any(host.split(j, mask) for j in range(2*host.m)), "uncrossed cut")
        freq = Counter(host.syndrome(x & mask) for x in host.accept)
        peak = max(peak, max(freq.values()))
        check(len(freq) > 1, "constant syndrome")
        # For a 1-rectangle any two opposite corners can be mixed.
        left = defaultdict(set)
        for x in host.accept:
            left[x & mask].add(x & ~mask)
        for r, cols in left.items():
            for s, other in left.items():
                if cols & other:
                    check(host.syndrome(r) == host.syndrome(s), "mixed corners")
        tested += 1
    print(f"Two-line ring, {host.packing_count} packings, {len(host.accept)} words, "
          f"{tested} nontrivial cuts, largest partial syndrome class {peak}.")


def conditional_changes():
    host = Ring(4, 3)
    # Opposite sites are at distance four on the incidence cycle.
    b = host.block
    choices = (
        (sum(host.ctrl), 0, 2),  # separate controls
        (sum(c[0] for c in host.cells.values()), 0, 2),  # split cells
        (((1 << b)-1) * (1+(1 << (2*b))), 4, 6),  # alternate full lines
    )
    count = 0
    largest = 0
    for mask, a, b_site in choices:
        for i, j in ((a, b_site), (b_site, a)):
            z, row = host.split(i, mask)
            _, other = host.split(j, mask)
            grouped = defaultdict(list)
            for x, packing in host.accept.items():
                deleted = [packing[t] for t in host.star(i)]
                y = x ^ union(deleted)
                check(not y & z, "replacement intersects outside")
                cond = host.syndrome(x & mask)[other]
                options = []
                for out in (y, y | z):
                    check(out in host.accept, "replacement invalid")
                    syndrome = host.syndrome(out & mask)
                    check(syndrome[other] == cond, "other condition changed")
                    options.append((out, syndrome[row]))
                check(options[0][1] != options[1][1], "unchanged row")
                grouped[cond].append((host.syndrome(x & mask)[row], options))

            # For these degree-two examples there are q+1 choices at each
            # of the three deleted sites, including the empty choice.
            bound = (host.q+1)**3
            for records in grouped.values():
                for target in {t for t, _ in records}:
                    load = Counter()
                    for _, options in records:
                        out = next(y for y, t in options if t != target)
                        load[out] += 1
                    largest = max(largest, max(load.values()))
                    check(max(load.values()) <= bound, "too many preimages")
                    check(sum(t != target for t, _ in records)*bound >= len(records),
                          "conditioned count")
                    count += 1
    print(f"Four-line ring, {host.packing_count} packings, {len(host.accept)} words, "
          f"{count} conditioned replacements, largest fiber {largest}/{bound}.")


def partial_families():
    # Enumerate all families of disjoint subcubes of the 3-dimensional cube.
    n = 3
    cubes = []
    for z in product((-1, 0, 1), repeat=n):
        points = sum(1 << x for x in range(1 << n)
                     if all(t < 0 or t == ((x >> i) & 1) for i, t in enumerate(z)))
        cubes.append((z, points))

    def visit(start, occupied, family):
        total = 0
        if family:
            total += 1
            shattered = shattered_sets(family, n)
            for j in range(n):
                split = [[x for x in family if x[j] == t] for t in (0, 1)]
                if all(split):
                    left, right = (shattered_sets(a, n) for a in split)
                    check((left | right) <= shattered, "lost subset")
                    check({s | (1 << j) for s in left & right} <= shattered, "lost split")
                    check(len(left)+len(right) <= len(shattered), "shattered count")
        for idx in range(start, len(cubes)):
            z, points = cubes[idx]
            if not occupied & points:
                total += visit(idx+1, occupied | points, family+[z])
        return total

    print(f"Checked the splitting inequality on {visit(0, 0, [])} nonempty "
          "families of pairwise disjoint subcubes on three coordinates.")


def shattered_sets(family, n):
    result = set()
    for mask in range(1 << n):
        support = bits(mask)
        seen = {tuple(x[j] for j in support) for x in family
                if all(x[j] != -1 for j in support)}
        if len(seen) == 1 << len(support):
            result.add(mask)
    return result


def routing(m=5):
    # The two gates are conjunctions of opposite implications.
    # A true trace for either uses one literal of each equal pair.
    mask = (1 << m) - 1
    full = mask | (mask << m)

    def g(word):
        return not ((word & mask) & ~(word >> m))

    def h(word):
        return not ((word >> m) & ~word)

    traces = []
    for x in range(1 << m):
        w = x | (x << m)
        u = (mask ^ x) | (x << m)
        v = full ^ u
        check(g(w) and h(w), "acceptance")
        for i in range(2*m):
            bit = 1 << i
            check(g(w ^ bit) == bool(v & bit), "below sensitivity")
            check(h(w ^ bit) == bool(u & bit), "outside sensitivity")
        for z in range(1 << (2*m)):
            if not ((z ^ w) & u):
                check(g(z), "below certificate")
            if not ((z ^ w) & v):
                check(h(z), "outside certificate")
        traces.append((w, u, v))

    patterns = set()
    for w, u, _ in traces:
        for y, _, v in traces:
            contradictions = (w ^ y) & u & v
            omitted = full ^ (u | v)
            check(bool(contradictions) == (w != y), "spliced signs")
            check(bool(omitted) == (w != y), "spliced support")
            patterns.add(tuple("!" if contradictions & (1 << i)
                               else "*" if omitted & (1 << i)
                               else str(((w if u & (1 << i) else y) >> i) & 1)
                               for i in range(m)))
    check(len(patterns) == 4**m, "missing formal pattern")
    print(f"Equality of {m} pairs, {len(traces)} disjoint certificate pairs, "
          f"{len(patterns)} formal patterns on the first {m} bits.")


if __name__ == "__main__":
    cuts()
    conditional_changes()
    partial_families()
    routing()
