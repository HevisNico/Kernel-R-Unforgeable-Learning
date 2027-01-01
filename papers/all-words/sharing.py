#!/usr/bin/env python3
"""Finite checks for stopped paths and conditional entropy.

Run with Python 3.10+ and the standard library. The Boolean tests use every
subset of internal gates in each example. Fractions and integer powers suffice
even for the Shannon entropy comparison. These tests are not asymptotic proofs.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def parity_circuit(n, shape):
    """Signed inputs to binary AND/OR gates. Number nodes starting at one."""
    gates = {}

    def gate(op, a, b):
        j = n + len(gates) + 1
        gates[j] = (op, a, b)
        return j

    def tree(inputs):
        if len(inputs) == 1:
            return inputs[0]
        cut = len(inputs) // 2 if shape == "balanced" else 1
        x, y = tree(inputs[:cut]), tree(inputs[cut:])
        if shape == "shared":
            both = gate("and", x, y)
            a, b = gate("and", x, -both), gate("and", y, -both)
        else:
            a, b = gate("and", x, -y), gate("and", -x, y)
        return gate("or", a, b)

    out = tree(list(range(1, n+1)))
    if shape == "redundant":
        # A rare event can be observed before the output even though its
        # value is irrelevant to the function. Count both parallel wires.
        event = gate("and", gate("and", 1, 2), 3)
        out = gate("and", out, gate("or", event, -event))
    check(out == max(gates), "last gate")
    return gates


def tables(n, gates):
    """Bit x in a mask stores the answer on input word x."""
    m = 1 << n
    universe = (1 << m) - 1
    values = {i+1: sum(1 << x for x in range(m) if x & (1 << i))
              for i in range(n)}

    def value(j, table):
        op, a, b = gates[j]
        left = table[abs(a)] ^ (universe if a < 0 else 0)
        right = table[abs(b)] ^ (universe if b < 0 else 0)
        return left & right if op == "and" else left | right

    for j in gates:
        values[j] = value(j, values)
    parity = sum(1 << x for x in range(m) if x.bit_count() % 2)
    check(values[max(gates)] == parity, "parity output")
    return values, value, universe


def stopped_paths(n, gates, stops):
    """Compare forward path enumeration with backward leaf multiplicities."""
    wires = {i: [] for i in range(1, n + len(gates)+1)}
    for j, (_, a, b) in gates.items():
        wires[abs(a)].append(j)
        wires[abs(b)].append(j)

    def forward(i):
        if i in stops:
            yield i
        else:
            for dest in wires[i]:
                yield from forward(dest)

    def leaves(j):
        for wire in gates[j][1:]:
            i = abs(wire)
            if i <= n:
                yield i
            elif i not in stops:
                yield from leaves(i)

    paths = {i: Counter(forward(i)) for i in range(1, n+1)}
    counts = {j: Counter(leaves(j)) for j in stops}
    for i, row in paths.items():
        check(sum(row.values()) > 0, "missing source")
        for j in stops:
            check(row[j] == counts[j][i], "stopped paths and leaves")
    return counts, {i: sum(row.values()) for i, row in paths.items()}


def weighted(counts, multiplicities):
    """Sum squared counts divided by corresponding nonzero multiplicities."""
    result = Fraction()
    for i, c in counts.items():
        if c:
            check(multiplicities[i] > 0, "change without a path")
            result += Fraction(c*c, multiplicities[i])
    return result


def check_claims(n, gates, data, stops, stats):
    """Test the conjunction even on guesses with an impossible prefix."""
    values, value, universe = data
    inputs = {i: values[i] for i in range(1, n+1)}
    for guess in product((0, universe), repeat=len(stops)):
        frozen = inputs.copy()
        bits = iter(guess)
        actual = predicted = universe
        for j in gates:
            formula = value(j, frozen)
            if j in stops:
                claimed = next(bits)
                actual &= universe ^ (values[j] ^ claimed)
                predicted &= universe ^ (formula ^ claimed)
                frozen[j] = claimed
            else:
                frozen[j] = formula
        check(actual == predicted, "transcript conjunction")
        stats["claims"] += 1
        stats["possible"] += int(bool(actual))


def first_changes(n, gates, tables_for_dag, stops, stats):
    values, value, universe = tables_for_dag
    m = 1 << n
    sources = range(1, n+1)
    counts, totals = stopped_paths(n, gates, stops)
    fanout = Counter(abs(wire) for _, a, b in gates.values() for wire in (a, b))
    if all(j in stops or fanout[j] < 2 for j in gates):
        check(sum(totals.values()) <= len(gates)+1, "unshared occurrences")
    # Each cell holds its words and the formula values obtained by freezing
    # the earlier observed nodes. Values outside the cell may differ.
    cells = [(universe, {i: values[i] for i in sources})]
    flips = Counter()
    variance = weighted_changes = Fraction()
    entropy_product = Fraction(1)
    for j in gates:
        if j not in stops:
            for _, table in cells:
                table[j] = value(j, table)
            continue
        next_cells = []
        change = Counter()
        cost = Fraction()
        for mask, table in cells:
            inside = value(j, table) & mask
            check(inside == (values[j] & mask), "wrong prefix restriction")
            outside = mask ^ inside
            a, b = inside.bit_count(), outside.bit_count()
            size = a+b
            edges = Counter()
            for x in range(m):
                if inside & (1 << x):
                    for i in sources:
                        if outside & (1 << (x ^ (1 << (i-1)))):
                            edges[i] += 1
            check(weighted(edges, counts[j]) <= a*b, "prefix rectangle bound")
            change.update(edges)
            cost += Fraction(4*a*b, m*size)
            # 4p(1-p) <= h_2(p) for p=a/size, after exponentiating.
            den = a**a * b**b  # the contribution at zero is one
            check((1 << (4*a*b)) * den**size <= size**(size*size), "entropy")
            entropy_product *= Fraction(size**size, den)
            stats["prefixes"] += 1
            stats["biased"] += int(a*b > 0 and a != b)
            for part, bit in ((outside, 0), (inside, universe)):
                if part:
                    next_cells.append((part, {**table, j: bit}))
        cells = next_cells
        prob = {i: Fraction(2*change[i], m) for i in sources}
        term = weighted(prob, counts[j])
        check(term <= cost, "averaged first-change bound")
        weighted_changes += term
        variance += cost
        flips.update(change)
    check(all(2*flips[i] == m for i in sources), "first changes do not partition flips")
    reciprocal = sum(Fraction(1, totals[i]) for i in sources)
    check(reciprocal <= weighted_changes <= variance, "reciprocal sum")
    check(sum(totals.values())*variance >= n*n, "aggregate path bound")
    sizes = [mask.bit_count() for mask, _ in cells]
    check(sum(sizes) == m, "lost a transcript fiber")
    check(entropy_product == Fraction(m**m, prod(s**s for s in sizes)), "entropy chain")
    stats["cuts"] += 1
    stats["fibers"] += len(cells)
    stats["edges"] += sum(flips.values())


def check_circuits():
    cases = [(3, "chain"), (4, "chain"), (4, "balanced"),
             (3, "shared"), (3, "redundant")]
    stats = Counter()
    for n, shape in cases:
        gates = parity_circuit(n, shape)
        data = tables(n, gates)
        out = max(gates)
        for mask in range(1 << (len(gates)-1)):
            stops = {j for i, j in enumerate(gates) if mask & (1 << i)}
            stops.add(out)
            check_claims(n, gates, data, stops, stats)
            first_changes(n, gates, data, stops, stats)
    check(stats["biased"] > 0, "no asymmetric prefix")
    check(stats["possible"] == stats["fibers"], "transcript support")
    print(f"Parity DAGs {len(cases)}, choices of stops {stats['cuts']}, "
          f"charged edges {stats['edges']}.")
    print(f"Nonempty prefixes {stats['prefixes']}, asymmetric nonconstant splits "
          f"{stats['biased']}.")
    print(f"Transcript and output claims {stats['claims']}, "
          f"nonempty fibers {stats['fibers']}.")


def check_terminals():
    """Finite routing example on a 12-cycle with six split chords.

    The chords join i to i+3 modulo 12 for each even i. Their positive
    ends are the terminals. Only the cycle edges remain available for
    shared paths. This one graph has edge expansion 1/3.
    """
    vertices = range(12)
    terminals = range(0, 12, 2)
    h = min(Fraction(sum(((s >> i) ^ (s >> ((i+1) % 12))) & 1 for i in vertices),
                     s.bit_count())
            for s in range(1, 1 << 12) if s.bit_count() <= 6)
    check(h == Fraction(1, 3), "cycle expansion")

    # After subtracting the base charge by fixed incidences, the two
    # ends leave residuals 1-x and y-1. Interior residual charges are zero.
    # Enumerate shared edge symbols for every possible path length.
    relations = {}
    for length in range(2, 12, 2):
        counts = Counter()
        for word in product(range(3), repeat=length):
            if all((a+b) % 3 == 0 for a, b in zip(word, word[1:])):
                counts[(1-word[0]) % 3, (word[-1]+1) % 3] += 1
        check(counts == {(x, x): 1 for x in range(3)}, "path relation")
        relations[length] = counts

    cuts = assignments = 0
    for marks in product(range(3), repeat=len(terminals)):
        if 1 not in marks or 2 not in marks:
            continue
        sides = {v: x for v, x in zip(terminals, marks) if x}
        # Enumerate the simple paths between consecutive marked vertices
        # on opposite sides. A disjoint family is a matching of these arcs.
        marked = list(sides)
        arcs = [(a, b) for a, b in zip(marked, marked[1:]+marked[:1])
                if sides[a] != sides[b]]
        families = ([arc for arc, keep in zip(arcs, mask) if keep]
                    for mask in product(range(2), repeat=len(arcs)))
        best = max((f for f in families if len({v for e in f for v in e}) == 2*len(f)),
                   key=len)
        lengths = [(b-a) % 12 for a, b in best]
        check(len(best) >= h*min(marks.count(1), marks.count(2))/(3+h), "routing")
        cuts += 1
        for bits in product(range(2), repeat=2*len(best)):
            x, y = bits[::2], bits[1::2]
            ways = prod(relations[d][a, b] for d, a, b in zip(lengths, x, y))
            check(ways == int(x == y), "terminal equality")
            assignments += 1
    print(f"Cycle example: {cuts} ordered terminal cuts, "
          f"{assignments} assignments on routed pairs.")


if __name__ == "__main__":
    check_circuits()
    check_terminals()
