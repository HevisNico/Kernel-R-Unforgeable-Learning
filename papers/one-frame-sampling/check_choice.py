#!/usr/bin/env python3
"""Finite checks for Remembering enough to choose later. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, log, log2


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def relative(x, n):
    """Use a representative with route zero fixed to zero, then drop it."""
    return (x ^ ((1 << n)-1) if x & 1 else x) >> 1


def direct_capacity(rows, n, early=False):
    """Try every physical setup, without using the column test."""
    best = attainable = 0
    for j in range(n):
        for a in range(1 << n):
            if a & (1 << j):
                continue
            usable = (1 << n)-1
            for x in rows:
                # A route works if its corrected setting matches x_j.
                target = ((x >> j) & 1)*((1 << n)-1)
                usable &= ~(x ^ a ^ target)
            attainable |= usable
            best = max(best, usable.bit_count())
    return attainable.bit_count() if early else best


def classes(rows, n):
    """Compute (4) from all possible rows."""
    counts = Counter(tuple(((x ^ rows[0]) >> i) & 1 for x in rows[1:])
                     for i in range(n))
    return max(counts.values())


def cover_count(n, k):
    """Minimum cover by actual setups, allowing a different menu in each set."""
    m = 1 << (n-1)
    covers = set()
    for menu in combinations(range(n), k):
        for j in range(n):
            for a in range(1 << n):
                if a & (1 << j):
                    continue
                mask = 0
                for pos in range(m):
                    x = pos << 1
                    if all(((x ^ a) >> i & 1) == (x >> j & 1) for i in menu):
                        mask |= 1 << pos
                covers.add(mask)

    @lru_cache(None)
    def cost(left):
        if not left:
            return 0
        first = left & -left
        return 1+min(cost(left & ~s) for s in covers if s & first)
    return cost((1 << m)-1)


def timing():
    covers = comparisons = 0
    for n in range(2, 6):
        for k in range(1, n+1):
            check(cover_count(n, k) == 1 << (k-1), "late-choice cover")
            covers += 1
        check(direct_capacity(list(range(1 << n)), n) == 1, "late, no record")
        check(direct_capacity(list(range(1 << n)), n, True) == n, "early choice")
        if n <= 4:
            for mask in range(1, 1 << (1 << (n-1))):
                rows = [i << 1 for i in range(1 << (n-1)) if mask >> i & 1]
                check(direct_capacity(rows, n) == classes(rows, n), "common setup")
                for i in range(n):
                    shifted = [x ^ (1 << i) for x in rows]
                    check(classes(shifted, n) == classes(rows, n), "no safe repair")
                comparisons += 1
    print(f"Timing: {covers} minimum covers, {comparisons} sets of possible settings")


def repeated():
    cases = graphs = 0
    for n in range(2, 6):
        for t in range(1, 4):
            seen = set()
            for word in product(range(n), repeat=t):
                for start in range(1 << n):
                    x, record = start, relative(start, n)
                    for i in word:
                        check(((x ^ (record << 1)) >> i & 1) == (x & 1), "act")
                        x ^= 1 << i
                        record ^= (1 << (n-1))-1 if i == 0 else 1 << (i-1)
                        check(relative(x, n) == record, "update")
                    seen.add((record, word))
                    cases += 1
            check(len(seen) == n**t * (1 << (n-1)), "suffix product")
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            pairs = [e for j, e in enumerate(edges) if mask >> j & 1]
            patterns = {tuple(((x >> i) ^ (x >> j)) & 1 for i, j in pairs)
                        for x in range(1 << n)}
            groups = [{i} for i in range(n)]
            for i, j in pairs:
                a = next(s for s in groups if i in s)
                b = next(s for s in groups if j in s)
                if a is not b:
                    a.update(b)
                    groups.remove(b)
            check(len(patterns) == 1 << (n-len(groups)), "family of pairs")
            graphs += 1
    print(f"Repeated acts: {cases} start and suffix pairs, {graphs} request graphs")


def make_columns(n, r, linear):
    """Choose truth tables starting with zero, including all r projections."""
    inputs = 1 << r

    def form(mask):
        return sum(((mask & u).bit_count() & 1) << u for u in range(inputs))

    columns = [0]+[form(1 << i) for i in range(r)]
    pool = (map(form, range(inputs)) if linear else range(0, 1 << inputs, 2))
    for f in pool:
        if len(columns) >= n:
            break
        if f not in columns:
            columns.append(f)
    return [columns[i % len(columns)] for i in range(n)]


def decode(columns, r, b):
    return [sum(((col >> u) & 1) << i for i, col in enumerate(columns))
            ^ (b << (r+1)) for u in range(1 << r)]


def loss():
    # Exhaust all 8! representations, every loss pattern, every surviving value.
    n = 4
    cached = {}
    groups = []
    for r in range(n):
        for lost in combinations(range(n-1), r):
            keep = 7 ^ sum(1 << i for i in lost)
            for s in range(8):
                if s & keep == s:
                    groups.append((r, [w for w in range(8) if w & keep == s]))
    extrema = [[n+1, 0] for _ in range(n)]
    for decoder in permutations(range(8)):
        for r, group in groups:
            key = tuple(sorted(decoder[w] for w in group))
            if key not in cached:
                cached[key] = direct_capacity([x << 1 for x in key], n)
            k = cached[key]
            extrema[r][0] = min(k, extrema[r][0])
            extrema[r][1] = max(k, extrema[r][1])
    check(extrema == [[4, 4], [2, 3], [1, 2], [1, 1]], "four-route extremes")
    print(f"Four routes: {factorial(8)} representations, {len(groups)} cases each")

    cases = 0
    for n in range(2, 11):
        for r in range(n):
            for linear in (False, True):
                bound = (1 << r) if linear else 1 << ((1 << r)-1)
                columns = make_columns(n, r, linear)
                seen = set()
                for b in range(1 << (n-r-1)):
                    rows = decode(columns, r, b)
                    check(classes(rows, n) == (n+bound-1)//bound, "lower example")
                    seen.update(rows)
                    cases += 1
                check(seen == set(range(0, 1 << n, 2)), "one bijection")
        # A trit encodes a known 0, known 1 or a missing bit.
        for pattern in product(range(3), repeat=n-1):
            fixed = sum(1 << (i+1) for i, p in enumerate(pattern) if p == 1)
            rows = [fixed]
            for i, p in enumerate(pattern):
                if p == 2:
                    rows += [x ^ (1 << (i+1)) for x in rows]
            check(classes(rows, n) == n-pattern.count(2), "common reference")
    print(f"Extremal constructions: {cases} surviving values and all reference losses through n=10")


def risk():
    n, r = 128, 3
    # In (7) changing the surviving bits only complements columns.
    columns = make_columns(n, r, False)
    check(len(set(columns)) == n, "every normalized column")
    for b in (0, (1 << 124)-1, int("53"*15, 16)):
        rows = decode(columns, r, b)
        check(classes(rows, n) == 1, "one certain option")
        for j in range(n):
            errors = []
            for i in range(n):
                errors.append(min(sum(((x >> i) & 1) ^ a != ((x >> j) & 1)
                                      for x in rows) for a in (0, 1)))
            counts = [sum(e <= d for e in errors) for d in range(5)]
            check(counts == [sum(comb(8, t) for t in range(d+1))
                             for d in range(4)]+[128], "risk levels")
    check(classes(decode(make_columns(n, r, True), r, 0), n) == 16, "affine")
    check(classes([i << 1 for i in range(8)], n) == 125, "protected")
    print(f"128 routes: certain offers 1, 16, 125. Risk thresholds in eighths: {counts}")


def enumerate_protected(n):
    """Enumerate decoders with optimal single losses, fixing D(0)=0 by translation."""
    size = 1 << (n-1)
    neighbours = [{y for y in range(size)
                   if (v ^ y).bit_count() in (1, n-1)} for v in range(size)]
    decoder = [0]*size
    used = {0}
    total = shared = 0

    def visit(w):
        nonlocal total, shared
        if w == size:
            total += 1
            if all(decoder[i] ^ decoder[i ^ (1 << j)] == decoder[1 << j]
                   for i in range(size) for j in range(n-1)):
                shared += 1
            return
        prev = [w ^ (1 << j) for j in range(n-1) if w >> j & 1]
        possible = set.intersection(*(neighbours[decoder[p]] for p in prev))
        for v in sorted(possible-used):
            decoder[w] = v
            used.add(v)
            visit(w+1)
            used.remove(v)

    visit(1)
    return total*size, shared*size


def rigidity():
    for n in range(3, 7):
        total, shared = enumerate_protected(n)
        check(shared == factorial(n)*(1 << (n-1)), "reference representations")
        check(total == (1152 if n == 4 else shared), "single losses")
        print(f"{n} routes: {total} optimal for every single loss, {shared} with a common reference")


def list_cover(win, n):
    """Proposition 1 on lists of one or two devices."""
    words = list(product(range(3), repeat=n))
    masks = set()
    for plans in words:
        masks.add(sum(1 << i for i, xs in enumerate(words)
                      if all(win[x] >> a & 1 for x, a in zip(xs, plans))))

    @lru_cache(None)
    def cost(left):
        if not left:
            return 0
        first = left & -left
        return 1+min(cost(left & ~m) for m in masks if m & first)
    return cost((1 << len(words))-1)


def relative_entropy(p, q):
    return sum(float(a)*log2(a/b) for a, b in zip(p, q) if a)


def general_price():
    # A finite search for a pair of minimax witnesses. Agreement of the
    # lower and upper certificates proves the value without a grid assumption.
    grid = [tuple(Fraction(a, 6) for a in v)
            for v in product(range(7), repeat=3) if sum(v) == 6]
    values = Counter()
    for win in product(range(1, 8), repeat=3):
        def chance(x, rule):
            return sum(p for a, p in enumerate(rule) if win[x] >> a & 1)

        def worst_plan(prior):
            return max(sum(p for x, p in enumerate(prior) if win[x] >> a & 1)
                       for a in range(3))

        v, rule = max((min(chance(x, q) for x in range(3)), q) for q in grid)
        upper, prior = min((worst_plan(p), p) for p in grid)
        check(upper == v, "finite minimax certificate")
        values[v] += 1
        for s in (v, (1+v)/2, Fraction(1)):
            rows = []
            for x in range(3):
                p = chance(x, rule)
                row = rule if p >= s else tuple(
                    w*(s/p if win[x] >> a & 1 else (1-s)/(1-p))
                    for a, w in enumerate(rule))
                check(sum(row) == 1 and chance(x, row) >= s, "feasible record")
                rows.append(row)
            target = relative_entropy([s, 1-s], [v, 1-v])
            check(max(relative_entropy(row, rule) for row in rows) <= target+1e-12,
                  "all priors upper bound")
            marginal = [sum(prior[x]*rows[x][a] for x in range(3)) for a in range(3)]
            info = sum(float(p)*relative_entropy(row, marginal)
                       for p, row in zip(prior, rows) if p)
            check(abs(info-target) < 1e-12, "minimax information")
        for n in (1, 2):
            size = list_cover(win, n)
            check(v**-n <= size <= ceil((1+n*log(3))*float(v**-n)), "cover bounds")
            if win == (6, 5, 3):
                check(size == n+1 and v == Fraction(2, 3), "three plans")
    print(f"General test: {sum(values.values())} feasible 3 by 3 tables, "
          "three success thresholds and two list sizes per table")


if __name__ == "__main__":
    timing()
    repeated()
    loss()
    risk()
    rigidity()
    general_price()
    print("All checks passed.")
