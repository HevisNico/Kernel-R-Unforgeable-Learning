#!/usr/bin/env python3
"""Finite checks for signed records, projected products and sinks.

Run with Python 3.10+ and the standard library. Bits 0 to 5 form a tag,
bits 6 and 7 a question, and bit 8 an existential witness. A signed name
claims one for a positive gate number and zero for a negative one.
This tests a small relation, not the asymptotic construction.
"""

from collections import Counter, defaultdict
from itertools import combinations, pairwise, product


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def bit(word, i):
    return (word >> i) & 1


def ordered(word, chain):
    return all(bit(word, i) <= bit(word, j) for i, j in pairwise(chain))


TAG, R = 63, 3
TAGS = {x for x in range(64) if ordered(x, range(5))}
CHAIN = (0, 1, 2, 8, 3, 4)


def has_grid(tags):
    for left in range(1, TAG):
        rows = defaultdict(set)
        for x in tags:
            rows[x & left].add(x & ~left)
        if any(len(set.intersection(*group)) >= R
               for group in combinations(rows.values(), R)):
            return True
    return False


def gates(x, z, a):
    # Gates 3 and 4 join a tag bit to the opposite question bit.
    return (bit(z, 0), bit(z, 1),
            int(not (bit(x, 0) or bit(z, 1))),
            int(not (bit(x, 4) or bit(z, 0))),
            int(z != 0) if x in TAGS else 1-a)


def matches(values, record):
    return all(values[abs(g)-1] == (g > 0) for g in record)


def solutions(j, record):
    """Local constraints. Replace the output claim by the chain with a witness."""
    rows = set()
    for w in range(512):
        if not ordered(w, CHAIN):
            continue
        z = (w >> 6) & 3
        if any(bit(z, abs(g)-1) != (g > 0) for g in record[1:-1]):
            continue
        if (not (bit(w, 4*j) or bit(z, 1-j))) == (record[-1] > 0):
            rows.add(w)
    return rows


def fibers(rows, mask):
    groups = defaultdict(set)
    for w in rows:
        groups[w & mask].add(w)
    return groups


def tree(j):
    bags = [(1 << u) | (1 << v) for u, v in pairwise(CHAIN)]
    bags += [(1 << 8) | (1 << 5), (1 << (4*j)) | (3 << 6)]
    edges = list(pairwise(range(5))) + [(2, 5), (4*j, 6)]
    adj = [set() for _ in bags]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    def side(u, v):
        mask = bags[v]
        for child in adj[v] - {u}:
            mask |= side(v, child)
        return mask

    for u, v in edges:
        check(side(u, v) & side(v, u) == bags[u] & bags[v], "running intersection")
    return bags, edges, adj, side


def sinks(j, rows, stats):
    bags, edges, adj, side = tree(j)
    options = {}
    for u, v in edges:
        sep = bags[u] & bags[v]
        directions = set()
        for key, group in fibers(rows, sep).items():
            for i, k in ((u, v), (v, u)):
                mask = side(i, k) & TAG & ~sep
                options[i, k, key] = {w & mask for w in group}
            left, right = options[v, u, key], options[u, v, key]
            tags = {w & TAG for w in group}
            check(tags == {x | y | (key & TAG) for x in left for y in right},
                  "edge product after projection")
            check(min(len(left), len(right)) < R, "two large sides")
            stats["two sides"] += min(len(left), len(right)) > 1
            if max(len(left), len(right)) >= R:
                directions.add(len(left) >= R)
        stats["reversals"] += len(directions) == 2

    covered = set()
    for i, bag in enumerate(bags):
        for key, group in fibers(rows, bag).items():
            branches = [options[i, k, key & bags[k]] for k in sorted(adj[i])]
            tags = {w & TAG for w in group}
            check(tags == {(key & TAG) | sum(parts) for parts in product(*branches)},
                  "bag product after projection")
            # Orient toward any side of size at least R. Break ties toward
            # the higher bag index. All members of this fiber agree locally.
            if any(len(options[i, k, key & bags[k]]) >= R or
                   (k > i and len(options[k, i, key & bags[k]]) < R) for k in adj[i]):
                continue
            check(all(len(branch) < R for branch in branches), "large sink branch")
            check(len(tags) < R**3, "sink bound")
            covered.update(group)
            stats["largest sink"] = max(stats["largest sink"], len(tags))
    check(covered == rows, "a sink for every witness")
    capacity = sum(1 << bag.bit_count() for bag in bags)
    check(len({w & TAG for w in rows}) < R**3 * capacity, "record bound")


def run(a, stats):
    universe = set(product(range(64), range(4)))
    target = {(x, z) for x in TAGS for z in range(4) if (z != 0) == a}
    covered, uses = set(), Counter()
    for j in range(1+a):
        for sign in (-1, 1):
            record = ((5, j+1) if a else (-5, -1, -2)) + (sign*(3+j),)
            rows = solutions(j, record)
            pairs = {(w & TAG, (w >> 6) & 3) for w in rows}
            check(pairs == {(x, z) for x, z in universe if matches(gates(x, z, a), record)},
                  "exact existential projection")
            check(pairs and pairs <= target, "record soundness")
            stats["ambiguous"] += len(rows) > len(pairs)
            sections = fibers({x | (z << 6) for x, z in pairs}, TAG)
            stats["coupled"] += len({len(s) for s in sections.values()}) > 1
            for section in sections.values():
                check(not {1, 2} <= {w >> 6 for w in section}, "incompatible questions")
            uses.update(sections.keys())
            covered |= pairs
            sinks(j, rows, stats)
    check(covered == target, "all questions at every tag")
    # For a=1 the questions 01 and 10 cannot use the same record.
    check(all(uses[x] >= 1+a for x in TAGS), "records per tag")
    incidences = sum(uses.values())
    check(incidences >= (1+a)*len(TAGS), "tag and record incidence count")
    print(f"Answer {a}. Covered {len(covered)} pairs with {incidences} tag-record incidences.")


if __name__ == "__main__":
    check(not has_grid(TAGS) and has_grid(range(64)), "grid test and positive control")
    stats = Counter()
    for a in (0, 1):
        run(a, stats)
    check(all(stats[k] for k in ("two sides", "reversals", "ambiguous", "coupled")),
          "missing nontrivial cases")
    print(f"{len(TAGS)} tags. Both sides vary in {stats['two sides']} edge fibers. "
          f"Largest sink fiber has {stats['largest sink']} tags.")
