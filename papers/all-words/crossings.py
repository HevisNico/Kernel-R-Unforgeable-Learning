#!/usr/bin/env python3
"""A complete graph on four positions. Check the actual binary circuit."""

from itertools import combinations, product

from active import check, evaluate, read
from frozen import basis, violations

EDGES = tuple(combinations(range(4), 2))


def make():
    # Ports 1..4 and 5..8 display x. Ports 9,10,11 display z,p,a.
    gates, raw = {}, {}

    def gate(op, l, r):
        name = 12 + len(gates)
        gates[name] = op, l, r
        return name

    def xor(l, r):
        u, v = gate("and", l, -r), gate("and", -l, r)
        return gate("or", u, v)

    def chain(terms):
        value, *rest = terms
        for other in rest:
            value = xor(value, other)
        return value

    edge_terms = []
    for i, j in EDGES:
        a, b = xor(i+1, j+1), xor(i+5, -(j+5))
        raw[i, j] = gates[a][1:] + gates[b][1:]
        edge_terms.append(xor(a, b))
    u = chain(edge_terms)
    v = chain([xor(i+1, i+5) for i in range(4)])
    # Six edges and four odd degrees. Leave the last position untouched.
    ports = [xor(xor(i, u), v) if i not in (4, 8) else i for i in range(1, 9)]
    t = chain([ports[0], ports[5], ports[2], ports[7], 10])
    out = gate("or", gate("and", -t, 9), gate("and", t, -11))
    return gates, raw, u, v, ports, out


def required(gates, values, n):
    """Intersection of the sets of names used by all unfolded proofs."""
    forced = {i: {i} for i in range(1, n+1)}
    for j, (op, a, b) in gates.items():
        if (op, values[j]) in (("and", 1), ("or", 0)):
            children = forced[abs(a)] | forced[abs(b)]
        else:
            children = set.intersection(*(forced[abs(w)] for w in (a, b)
                                          if read(values, w) == values[j]))
        forced[j] = children | {j}
    return forced


def main():
    gates, raw, u, v, ports, out = make()
    values = [evaluate(11, gates, word, {}) for word in range(2048)]
    for ev in values:
        check(ev[u] == ev[v], "equal parity")
        check(all(ev[b] == ev[y] for b, y in enumerate(ports, 1)), "changed raw port")
    check(all(len({ev[g] for ev in values}) == 2 for g in gates), "constant gate")
    interventions = trials = 0
    for x, z in product(range(16), range(2)):
        p = x.bit_count() & 1
        word = x | (x << 4) | (z << 8) | (p << 9) | (z << 10)
        actual = values[word]
        flips = [word ^ (17 << i) for i in range(4)]
        check(actual[out] == z and all(values[w][out] != z for w in flips), "sample")
        forced = required(gates, actual, 11)[out]
        chosen = {}
        for edge, terms in raw.items():
            name, = [g for g in terms if actual[g]]
            check(name in forced, "missing forced minterm")
            check(evaluate(11, gates, word, {name: 0})[out] != z, "intervention")
            chosen[edge] = name
            interventions += 1
        # Freeze every forced gate, then examine the crossing columns.
        claims = {j: actual[j] for j in gates if j in forced}
        frozen = {w: evaluate(11, gates, w, claims) for w in flips}
        b = violations(gates, claims, frozen, flips)
        for edge, g in chosen.items():
            expect = [int(i in edge) for i in range(4)]
            check(b[g] == expect, "frozen column")
            check([actual[g]-values[w][g] for w in flips] == expect, "live column")
        # 0 denotes deletion. Other colours are distinct remaining parts.
        for colours in product(range(4), repeat=4):
            if len(set(colours) - {0}) < 2:
                continue
            crossing = [g for (i, j), g in chosen.items()
                        if colours[i]*colours[j] and colours[i] != colours[j]]
            for prime in (2, 3, 5):
                check(len(basis(b, crossing, prime)) >= 3-colours.count(0), "tree rank")
                trials += 1
    print(f"Parity identity on {len(values)} physical words, {len(gates)} varying gates.")
    print(f"Forced minterms: {interventions} interventions, {trials} rank checks.")


if __name__ == "__main__":
    main()
