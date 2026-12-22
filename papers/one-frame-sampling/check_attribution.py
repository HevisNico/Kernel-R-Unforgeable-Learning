#!/usr/bin/env python3
"""Exact finite checks for the source attribution appendix. Python 3.10+."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

SIGNS = (-1, 1)


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def lists():
    """Enumerate normalized pairs. Later order is independent of the source."""
    cases = histories = 0
    for d, n in product(range(2, 6), range(5)):
        counts = defaultdict(Counter)
        for theta, other in product(range(d), repeat=2):
            if other == theta:
                continue  # The target trial has distinct effects.
            for side in (0, 1):
                first = (theta, other) if side == 0 else (other, theta)
                for extras in product(range(d), repeat=n):
                    future = tuple(tuple(sorted((theta, x))) for x in extras)
                    counts[first, future][side] += 1
        total = sum(sum(c.values()) for c in counts.values())
        best = sum(max(c.values()) for c in counts.values())
        check(total == 2*d*(d-1)*d**n, "list mass")
        check(F(best, total) == 1-F(1, 2*d**n), "candidate elimination")
        histories += total
        cases += 1
    print(f"Distinct initial pairs: {cases} cases, {histories} weighted histories")


def weights(mean):
    """Integer weights for a sign with the specified rational mean."""
    return [(s, mean.denominator+s*mean.numerator) for s in SIGNS
            if mean.denominator+s*mean.numerator]


def advance(law, alpha, rho):
    out = Counter()
    # After normalization, the two entries are the current wiring and a
    # fair distractor. Their order has no effect on the recorded sum.
    for (theta, side, w, clues), mass in law.items():
        for (r, mr), (f, mf), other in product(weights(rho), weights(alpha), SIGNS):
            current = theta*r
            g = (current+other)//2
            out[current, side, w*f, clues+(g,)] += mass*mr*mf
    return out


@lru_cache(maxsize=None)
def ports(clues):
    # The magnitude of x is independent of sign errors. Its sign at the
    # observation date is w, which will be applied when scoring y.
    b, c = F(1, 5), F(3, 5)
    amplitude, y, z = F(1), F(0), F(0)
    for g in clues:
        y = c*y+amplitude*g
        z = b*z+g
        amplitude *= b
    return y, z


def best_and_port(table, old):
    """Optimize by direct counts, then check the physical port for every row."""
    total = best = 0
    for (w, clues, v), sides in table.items():
        y, z = ports(clues)
        drive = w*y if old else v*z
        if not drive:
            check(sides[1] == sides[-1], "silent on an informative row")
        else:
            check(sides[1 if drive > 0 else -1] == max(sides.values()), "port choice")
        best += max(sides.values())
        total += sum(sides.values())
    return F(best, total)


def scores(law, rho):
    old, new = defaultdict(Counter), defaultdict(Counter)
    first_hits = first_right = 0
    for (theta, side, w, clues), mass in law.items():
        if clues and clues[-1] and not any(clues[:-1]):
            first_hits += mass
            y, _ = ports(clues)
            if w*y*side > 0:
                first_right += mass
        for (r, mr), new_side in product(weights(rho), SIGNS):
            v = theta*r*new_side  # Condition on a fresh distinct pair.
            key = (w, clues, v)
            old[key][side] += mass*mr
            new[key][new_side] += mass*mr
    # Each ablation removes one argument of the old source decision.
    for keep_record in (False, True):
        ablated = defaultdict(Counter)
        for (w, clues, v), counts in old.items():
            ablated[(w if keep_record else clues), v].update(counts)
        check(all(row[1] == row[-1] for row in ablated.values()), "ablation")
    return (best_and_port(old, True), best_and_port(new, False),
            F(first_hits, sum(law.values())), F(first_right, sum(law.values())),
            len(old))


def binary():
    cases = rows = 0
    for alpha, rho in product((F(0), F(4, 5), F(1)), (F(0), F(1, 2), F(1))):
        law = Counter((theta, side, theta*side, ()) for theta, side in product(SIGNS, repeat=2))
        partial = F(0)
        fixed = []
        for n in range(7):
            old, new, hits, right, count = scores(law, rho)
            k = sum(((rho/2)**j for j in range(1, n+1)), F(0))
            check(old == (1+alpha**n*k)/2, "old score")
            check(new == (1+k)/2, "next score")
            if n:
                check(hits == F(1, 2**n), "first response time")
                check(right/hits == (1+(alpha*rho)**n)/2, "first response choice")
                partial += right
            fixed.append(old)
            cases += 1
            rows += count
            if n < 6:
                law = advance(law, alpha, rho)
        # Add the exact geometric tails beyond the enumerated six dates.
        x = alpha*rho/2
        first = partial + F(1, 2**7) + x**7/(2*(1-x))
        check(first == (1+alpha*rho/(2-alpha*rho))/2, "first response sum")
        if alpha == F(4, 5) and rho == 1:
            check(max(fixed) == fixed[2] == F(37, 50), "best of enumerated dates")
            check(first == F(5, 6), "spontaneous response")
            print(f"Stable example: first three scores {fixed[0]}, {fixed[1]}, {fixed[2]}")
            print(f"First spontaneous response with geometric tail: {first}")
    print(f"Binary experiments: {cases} tables, {rows} observed rows, two ports per row")
    print("Both ablations give chance accuracy for the old episode.")


if __name__ == "__main__":
    lists()
    binary()
    print("All checks passed.")
