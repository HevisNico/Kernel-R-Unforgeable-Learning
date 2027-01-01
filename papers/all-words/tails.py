#!/usr/bin/env python3
"""Exhaust the small-component sandwich and the replacement injection.

Run with Python 3.10+ and the standard library. The test uses Z/3Z on a
four-cycle with two incident lines per variable and two variables per
line. A line has two control ports and two cells of three ports. Line j
requires z_j + z_(j+1) = [j=0] modulo 3. The four active equations with
all variables free are inconsistent by alternating addition.

We independently enumerate all packing unions and all words in the two
local cell formats. An active equation with no free variable is checked
locally, before testing the connected components of free variables.
The example does not test the asymptotic tail estimate for A5.
"""

from collections import Counter
from itertools import product


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


P, N = 3, 4
G, V = range(P), range(N)
ends = [(j, (j+1) % N) for j in V]
target = [int(j == 0) for j in V]
incident = [[j for j in V if v in ends[j]] for v in V]
stride = 2 + 2*P
control = [3 << (j*stride) for j in V]
ports = {(j, v): [1 << (j*stride + 2 + side*P + g) for g in G]
         for j in V for side, v in enumerate(ends[j])}
full = {key: sum(cell) for key, cell in ports.items()}


def packing_unions():
    """Choose zero or one lesson per site, independently of cell decoding."""
    menus = []
    for j, (u, v) in enumerate(ends):
        menus.append([control[j] | ports[j, u][g] | ports[j, v][h]
                      for g, h in product(G, repeat=2) if (g+h) % P == target[j]])
    for v in V:
        menus.append([sum(full[j, v] ^ ports[j, v][g] for j in incident[v])
                      for g in G])
    words = {0}
    for lessons in menus:
        check(len(lessons) == P and all(a & b for a in lessons for b in lessons),
              "two lessons at a site should intersect")
        words = words | {w | lesson for w in words for lesson in lessons if not w & lesson}
    return words


def cells(v, active):
    """Return port masks and the displayed readings, or None for a free name."""
    on = [j for j in incident[v] if j in active]
    for values in product(G, repeat=len(on)):
        labels = dict(zip(on, values))
        yield sum(ports[j, v][labels[j]] for j in on), labels
    if len(on) == len(incident[v]):
        yield sum(full[j, v] for j in on), None
    else:
        for g in G:
            yield (sum(full[j, v] if j in active else full[j, v] ^ ports[j, v][g]
                       for j in incident[v]), {j: g for j in on})


def local_words():
    for mask in range(1 << N):
        active = {j for j in V if mask >> j & 1}
        controls = sum(control[j] for j in active)
        for choice in product(*(cells(v, active) for v in V)):
            yield controls | sum(c[0] for c in choice), active, [c[1] for c in choice]


def components(vertices):
    remaining = set(vertices)
    result = []
    while remaining:
        queue = [remaining.pop()]
        for v in queue:
            for j in incident[v]:
                for u in ends[j]:
                    if u in remaining:
                        remaining.remove(u)
                        queue.append(u)
        result.append(frozenset(queue))
    return result


connected = []
for mask in range(1, 1 << N):
    subset = frozenset(v for v in V if mask >> v & 1)
    if len(components(subset)) == 1:
        connected.append(subset)


def solve_component(block, displayed):
    names = sorted(block)
    rows = [j for j in V if block.intersection(ends[j])]
    for values in product(G, repeat=len(names)):
        chosen = dict(zip(names, values))
        if all(sum(chosen[v] if v in block else displayed[v][j]
                   for v in ends[j]) % P == target[j] for j in rows):
            return chosen
    return None


def replacements(w, selected, active, displayed, witness):
    """Replace each selected name by an independent singleton per incidence."""
    removed = sum(full[j, v] for v in selected for j in incident[v])
    check(w & removed == removed, "replacement of a nonfree cell")
    menus = []
    exponent = 0
    for j, pair in enumerate(ends):
        changed = [v for v in pair if v in selected]
        if not changed:
            continue
        check(j in active, "inactive line meets a free name")
        fixed = sum(witness[v] if displayed[v] is None else displayed[v][j]
                    for v in pair if v not in selected)
        options = [sum(ports[j, v][a] for v, a in zip(changed, values))
                   for values in product(G, repeat=len(changed))
                   if (fixed + sum(values)) % P == target[j]]
        check(len(options) == P**(len(changed)-1), "line multiplicity")
        exponent += len(changed)-1
        menus.append(options)
    outputs = {(w ^ removed) | sum(additions) for additions in product(*menus)}
    check(len(outputs) == P**exponent, "joint multiplicity")
    for out in outputs:
        check(out | removed == w, "refilling did not recover the word")
        check(w.bit_count()-out.bit_count() == 2*(P-1)*len(selected), "weight change")
    return outputs


def main():
    packed = packing_unions()
    check(0 in packed and (1 << (N*stride))-1 not in packed, "extreme words")
    seen, injections, sources = set(), set(), Counter()
    counts, low, high = Counter(), Counter(), Counter()
    for w, active, displayed in local_words():
        check(w not in seen, "overlapping local formats")
        seen.add(w)
        free = {v for v in V if displayed[v] is None}
        fixed_failure = any(free.isdisjoint(ends[j]) and
                            sum(displayed[v][j] for v in ends[j]) % P != target[j]
                            for j in active)
        witness, bad = {}, []
        blocks = components(free)
        for block in blocks:
            assignment = solve_component(block, displayed)
            if assignment is None:
                bad.append(block)
            else:
                witness.update(assignment)
        accepted = w in packed
        check(accepted == (not fixed_failure and not bad), "decoding disagrees with packing")
        choices = [s for s in connected if s <= free]
        # A connected k-set exists precisely when a free component has
        # at least k vertices. Check both descriptions independently.
        for k in range(1, N+2):
            upper = not fixed_failure and all(len(s) >= k for s in bad)
            lower = upper and not any(len(s) == k for s in choices)
            check(lower == (accepted and all(len(s) < k for s in blocks)),
                  ("component cutoff", k))
            check(lower <= accepted <= upper, ("sandwich", k))
            low[k] += lower
            high[k] += upper
        if fixed_failure:
            # Even replacing every free name leaves the failed fixed row.
            counts["fixed failures"] += 1
            counts["both failures"] += bool(bad)
            continue
        if not accepted:
            check(bool(bad), "missing infeasible component")
            choices = [frozenset().union(*bad)]
            counts["several bad"] += len(bad) > 1
            counts["bad and good"] += bool(witness)
        for s in choices:
            sources[s] += 1
            outcomes = replacements(w, s, active, displayed, witness)
            for out in outcomes:
                check(out in packed, "replacement is not a packing union")
                check((s, out) not in injections, "collision at a fixed replacement set")
                injections.add((s, out))
            counts["positive" if accepted else "negative"] += len(outcomes)
            counts["multiple choices"] += len(outcomes) > 1

    # For binary lines, the exponent is the number of internal edges.
    totals = Counter(s for s, out in injections)
    for s, count in sources.items():
        internal = sum(u in s and v in s for u, v in ends)
        check(totals[s] == count * P**internal <= len(packed), "fixed-set count")
    check(packed <= seen, "a packing failed the local formats")
    check(low[N+1] == high[N+1] == len(packed), "large cutoff")
    for key in ("positive", "negative", "several bad", "bad and good",
                "both failures", "multiple choices"):
        check(counts[key] > 0, ("untested case", key))
    print(f"Four-cycle over Z/3Z. Local formats {len(seen)}, packing unions {len(packed)}.")
    print(f"Fixed-line failures {counts['fixed failures']}, including "
          f"{counts['both failures']} with an infeasible free component.")
    print(f"After fixed checks, several bad components {counts['several bad']}, "
          f"both good and bad components {counts['bad and good']}.")
    print("k, lower, exact, upper")
    for k in range(1, N+2):
        print(k, low[k], len(packed), high[k])
    print(f"Injective pairs (set, outcome) {len(injections)}, "
          f"{counts['positive']} from acceptances and {counts['negative']} from rejections.")


if __name__ == "__main__":
    main()
