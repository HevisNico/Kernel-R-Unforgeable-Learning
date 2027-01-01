#!/usr/bin/env python3
"""Exhaustive small lower bounds in the signed basis and exact map counts."""

from itertools import combinations
from math import factorial, prod

from active import check


def tables(n):
    return [sum(((w >> j) & 1) << w for w in range(1 << n)) for j in range(n)]


def extend(state, mask):
    """One AND of signed wires, up to free complementation and De Morgan."""
    options = set()
    for a, b in combinations(state, 2):
        for t in (a & b, a & ~b, b & ~a, a | b):
            options.add(min(t, mask ^ t))
    return options.difference(state, {0})


def lower(n, target, bound):
    """Exclude strictly smaller circuits by their available truth tables."""
    mask = (1 << (1 << n))-1
    goal = min(target, mask ^ target)
    start = frozenset(min(t, t ^ mask) for t in tables(n))
    check(goal and goal not in start, "literal or constant target")
    states = {start}
    # Keep every distinct state up to bound-3. For the last two gates
    # only a gate using the new result can improve the smaller circuit.
    for _ in range(bound-3):
        following = set()
        for state in states:
            choices = extend(state, mask)
            check(goal not in choices, "shorter circuit")
            following.update(state | {t} for t in choices)
        states = following
    for state in states:
        choices = extend(state, mask)
        check(goal not in choices, "penultimate gate")
        for t in choices:
            for a in state:
                for v in (a & t, a & ~t, t & ~a, a | t):
                    check(v != goal and v != (goal ^ mask), "last gate")
    return len(states)


def small():
    x, p, z = tables(3)
    # XOR witness, followed by one gate. Q is the literal z.
    t = (x & ~p) | (~x & p)
    check(t == x ^ p, "parity witness")
    for fun in (t | z, (~t) & z):
        lower(3, fun, 4)
    x, p, z, a = tables(4)
    t = (x & ~p) | (~x & p)
    target = (~t & z) | (t & ~a)
    count = lower(4, target, 6)
    print(f"Two optima of 4 gates. Free controls: 6 gates, {count} three-gate states.")


def maps(labels):
    if not sum(labels):
        yield ()
        return
    for i, n in enumerate(labels):
        if n:
            labels[i] -= 1
            for tail in maps(labels):
                yield (i,) + tail
            labels[i] += 1


def batches():
    total = cases = 0
    for q, r in [(3, 2), (3, 3), (4, 2)]:
        balanced = list(maps([r]*q))
        total += len(balanced)
        check(len(balanced)*factorial(r)**q == factorial(q*r), "balanced count")
        for delete in range(q):
            for k in range(1, q+1):
                group = [-1 if i < delete else (i-delete)//k for i in range(q)]
                fixed = tuple(c for c in group for _ in range(r))
                hits = sum(tuple(group[i] for i in pi) == fixed for pi in balanced)
                denominator = prod(factorial(fixed.count(c)) for c in set(fixed))
                check(hits*factorial(q*r) == len(balanced)*denominator, "block fraction")
                check(hits*(1 << (q*r))*((q+k-1)//k)**((q-delete)*r)
                      >= len(balanced), "probability bound")
                cases += 1
    print(f"Fixed block counts: {total} balanced maps, {cases} parameter choices.")


if __name__ == "__main__":
    small()
    batches()
