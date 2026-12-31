#!/usr/bin/env python3
"""Check the command-tree identity for the two branches p = 2, 3.

Run with python3 -B guards.py (standard library). Enumerate all vertex orders
and edge labels on an oriented four-cycle, then all binary activation and
selector flags on a balanced tree. We evaluate the identity over the integers.
The checks concern decoded symbols and flags, not the physical tensor cost.
"""

from collections import Counter
from itertools import permutations, product

# Each edge is oriented from the left part to the right part of K_{2,2}.
H = ((0, 2), (0, 3), (1, 2), (1, 3))
CHARGES = {2: (1, 0, 0, 0), 3: (0, -1, 0, 0)}
N = 4


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def tree():
    """Each node has a half-open leaf interval [lo, hi) and a parent index."""
    nodes = []

    def add(lo, hi, parent):
        node = len(nodes)
        nodes.append((lo, hi, parent))
        if hi > lo + 1:
            mid = (lo + hi) // 2
            add(lo, mid, node)
            add(mid, hi, node)

    add(0, N, None)
    return nodes


def profiles(p):
    """For each distinct L, retain the positions failing on every realization."""
    charges = CHARGES[p]
    check(sum(charges) % p != 0, "total charge must be nonzero")
    forced = {}
    cases = 0
    widths = set()
    for order in permutations(range(N)):
        cuts = []
        for i in range(N + 1):
            side = set(order[:i])
            # A defect is the charge minus outgoing plus incoming labels.
            cuts.append([(e, int(v in side) - int(u in side))
                         for e, (u, v) in enumerate(H) if (u in side) != (v in side)])
        widths.add(max(map(len, cuts)))
        for labels in product(range(p), repeat=len(H)):
            defects = list(charges)
            for x, (u, v) in zip(labels, H):
                defects[u] -= x
                defects[v] += x
            failures = {i for i, v in enumerate(order) if defects[v] % p}
            prefix = tuple(int(sum(defects[v] for v in order[:i]) % p == 0)
                           for i in range(N + 1))
            check(prefix[0] == 1 and prefix[N] == 0, "prefix endpoints")
            for i, cut in enumerate(cuts):
                # Compute L_i a second way using only the prefix cut.
                charge = sum(charges[v] for v in order[:i])
                balance = charge + sum(sign * labels[e] for e, sign in cut)
                check(prefix[i] == int(balance % p == 0), "prefix scope")
            forced.setdefault(prefix, set(range(N))).intersection_update(failures)
            cases += 1
    for prefix, failures in forced.items():
        check(all(prefix[i] == prefix[i+1] or i in failures for i in range(N)),
              "a nonzero difference requires a failed vertex equation")
    print(f"p = {p}. Checked {cases} order/label pairs, {len(forced)} prefix profiles "
          f"and maximum cut sizes {sorted(widths)}.")
    return forced


def branch(p, flags, nodes, forced, counts):
    # A node flag is 2*tau + s. The two active codes are exactly 2 and 3.
    q = [int(flag == p) for flag in flags]
    values = []
    for prefix, failures in forced.items():
        result = 0
        for a, (lo, hi, parent) in enumerate(nodes):
            interval = prefix[lo] - prefix[hi]
            if hi == lo + 1:
                term = q[a] * interval
                if term:
                    check(flags[a] == p and lo in failures, "leaf attribution")
                    counts["leaf"] += 1
                result += term
            if parent is not None:
                term = (q[parent] - q[a]) * interval
                if term:
                    # Charge a disagreement to one failed copy equation.
                    if flags[parent] // 2 != flags[a] // 2:
                        counts["activation copy"] += 1
                    else:
                        check(flags[parent] % 2 != flags[a] % 2, "selector attribution")
                        counts["selector copy"] += 1
                result += term
        check(result == q[0], "branch does not telescope to its root guard")
        values.append(result)
    return values


def main():
    nodes = tree()
    check(len(nodes) == 2 * N - 1, "full binary tree")
    forced = {p: profiles(p) for p in (2, 3)}
    counts = Counter()
    coherent = noisy = cases = 0
    for flags in product(range(4), repeat=len(nodes)):
        if len(set(flags)) == 1:
            coherent += 1
        else:
            noisy += 1
        root_term = 1 - flags[0] // 2
        if root_term:
            check(flags[0] < 2, "activation at the root")
            counts["root"] += 1
        left = branch(2, flags, nodes, forced[2], counts)
        right = branch(3, flags, nodes, forced[3], counts)
        for a, b in product(left, right):
            check(root_term + a + b == 1, "full command-tree identity")
            cases += 1
    check(all(counts[k] for k in ("root", "leaf", "activation copy", "selector copy")),
          "missing attribution case")
    print(f"Tree with {len(nodes)} nodes. Tested {coherent} coherent and {noisy} "
          "inconsistent flag assignments.")
    print(f"All {cases} combinations of flags and prefix profiles give one.")
    print("Nonzero terms were checked against root activation, vertex equations "
          "and both kinds of copy equations.")


if __name__ == "__main__":
    main()
