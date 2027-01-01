#!/usr/bin/env python3
"""Finite checks for the two block dictionaries and their proof cuts.

Run with Python 3.10+ and the standard library. The test circuit computes
parity in both modes. Its repeated output forces two uses of every block
in the matching proof. These tests are not asymptotic proofs.
"""

from collections import Counter
from functools import reduce
from itertools import product


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def circuit(blocks):
    """Signed inputs, then a mode bit, then binary gates in evaluation order."""
    selector = 1 + sum(map(len, blocks))
    one = selector + 1
    gates, roots, literals, outputs = {}, {}, {}, {}

    def gate(op, a, b):
        j = one + len(gates) + 1
        gates[j] = op, a, b
        return j

    for mode in (0, 1):
        # A matching proof needs both children of AND at one, OR at zero.
        both, choose = (min, max) if mode else (max, min)
        decoded = literals[mode] = {}
        for block in blocks:
            start = len(gates)
            # Prefixes in lexicographic order. At zero use the dual clauses.
            row = []
            for i in block:
                pair = [i if b == mode else -i for b in (0, 1)]
                row = [gate(both, a, b) for a in row for b in pair] or pair
            if len(block) == 1:
                row = [gate(both, a, one if mode else -one) for a in row]
            for word, j in enumerate(row):
                roots[mode, block, word] = j

            # Decode the last coordinate, then forget it in adjacent pairs.
            for i in reversed(block):
                for b in (0, 1):
                    decoded[i if b == mode else -i] = reduce(
                        lambda a, c: gate(choose, a, c), row[b::2])
                if len(row) > 2:
                    row = [gate(choose, a, b) for a, b in zip(row[::2], row[1::2])]
            check(len(gates) - start <= 5 * (1 << len(block)), "dictionary size")

        odd, even = decoded[1], decoded[-1]
        for i in range(2, selector):
            x, nx = decoded[i], decoded[-i]
            odd, even = (gate(max, gate(min, odd, nx), gate(min, even, x)),
                         gate(max, gate(min, even, nx), gate(min, odd, x)))
        outputs[mode] = gate(both, odd, odd)
    out = gate(max, gate(min, selector, outputs[1]), gate(min, -selector, outputs[0]))
    return gates, roots, literals, out


def proof_cut(blocks, gates, roots, out, value, mode):
    """Unfold above the chosen roots. Identify signed data by source index."""
    both = min if mode else max
    dictionary = set(roots.values())
    hits, upper, edges = Counter(), set(), []

    def prove(j, below=False):
        check(value[j] == mode, "wrong proof value")
        if j not in gates:
            return abs(j)
        if j in dictionary:
            hits[j] += 1
            if hits[j] > 1:
                return j
            below = True
        node = j
        if not below:
            node = out + len(upper) + 1
            upper.add(node)
        op, a, b = gates[j]
        children = (a, b) if op is both else (a if value[a] == mode else b,)
        for child in children:
            dest = prove(child, below)
            if dest in data or dest in gates or dest in upper:
                edges.append((node, dest))
        return node

    data = set().union(*blocks)
    top = prove(out)
    cut = set()
    for block in blocks:
        word = sum(value[i] << k for k, i in enumerate(reversed(block)))
        cut.add(roots[mode, block, word])
    check(set(hits) == cut and len(cut) == len(blocks), "one matching root per block")
    check(min(hits.values()) >= 2, "root not shared")

    # Keep parallel edges when counting cycles. Test every surviving component.
    adj = {v: [] for edge in edges for v in edge if v not in cut}
    for a, b in edges:
        if a in adj and b in adj:
            adj[a].append(b)
            adj[b].append(a)
    check(data <= adj.keys(), "missing data")
    reads = Counter(v for _, v in edges if v in data)
    check(reads == Counter(data), "data must be read exactly once")
    unseen = set(adj)
    while unseen:
        component = [unseen.pop()]
        for v in component:
            for w in adj[v]:
                if w in unseen:
                    unseen.remove(w)
                    component.append(w)
        check(sum(len(adj[v]) for v in component) == 2*(len(component)-1), "cycle")
        bits = data.intersection(component)
        if top in component:
            check(not bits and upper.issubset(component), "upper tree")
        else:
            check(bits and any(bits.issubset(block) for block in blocks), "mixed blocks")


def physical_check():
    """Exhaust all assignments to two groups of eight physical ports.

    The low nibble displays the bit and the high nibble its complement.
    Forcing an entire block makes the two short branches exact. Everywhere
    else the fallback literal must be used. Masks encode all 16 wires.
    """
    full = (1 << 16) - 1
    patterns = [0xf0f0, 0x0ff0, 0xf00f, 0x0f0f]
    valid = 0
    for word in range(1 << 16):
        # Make each group test independently. Build conjunctions at the end.
        slots = [[all(((word ^ value) >> j) & 1 == 0
                      for j in range(start, start+8))
                  for value in patterns] for start in (0, 8)]
        terms = [lo and hi for lo, hi in zip(*slots)]
        ok = any(terms)
        check(sum(terms) == int(word in patterns), "coherent block indicator")
        valid += ok
        # Section 21 uses U_D as the terminal threshold. This adds
        # a final case precisely for the inconsistent physical words.
        remaining, selected = True, []
        for term in terms:
            selected.append(remaining and term)
            remaining = remaining and not selected[-1]
        thresholds = [remaining]
        for entry in reversed(selected):
            thresholds.append(entry or thresholds[-1])
        thresholds.reverse()
        decoded = [a and not b for a, b in zip(thresholds, thresholds[1:])]
        check(decoded == terms and remaining == (not ok), "terminal threshold")
        for sign in (0, full):
            literal = word ^ sign
            ones, zeroes = 0, 0
            for i, hit in enumerate(terms):
                if hit:
                    ones |= patterns[i] ^ sign
                    zeroes |= patterns[i] ^ full ^ sign
            first = ones | (0 if ok else literal)
            second = (full ^ zeroes) & (full if ok else literal)
            check(first == second == literal, "physical fallback")
            third = literal if thresholds[-1] else 0
            for i, hit in enumerate(decoded):
                if hit:
                    third |= patterns[i] ^ sign
            check(third == literal, "threshold fallback")
            if ok:
                check(ones == literal and zeroes == full ^ literal, "chosen entry")
    check(valid == 4, "number of coherent assignments")
    print(f"Both physical fallbacks on {1 << 16} words, {valid} coherent, both signs at 16 ports.")


def main():
    cases = [(1, 1), (2, 2), (3, 2), (4, 1), (5, 3), (3, 3, 2)]
    proofs, decodes = Counter(), 0
    for widths in cases:
        blocks = []
        for k, width in enumerate(widths):
            first = 1 + sum(widths[:k])
            blocks.append(tuple(range(first, first+width)))
        gates, roots, literals, out = circuit(blocks)
        for bits in product((0, 1), repeat=sum(widths)):
            parity = sum(bits) % 2
            for mode in (0, 1):
                value = dict(enumerate(bits + (mode, 1), 1))
                value.update({-i: 1-b for i, b in value.items()})
                for j, (op, a, b) in gates.items():
                    value[j] = op(value[a], value[b])
                for i, j in literals[mode].items():
                    check(value[i] == value[j], "signed literal")
                    decodes += 1
                check(value[out] == parity, "parity")
                if mode == parity:
                    proof_cut(blocks, gates, roots, out, value, mode)
                    proofs[mode] += 1
    print(f"Block layouts {len(cases)}, signed literal checks {decodes}.")
    print(f"Shared roots and residual forests in {proofs[0]} zero proofs "
          f"and {proofs[1]} one proofs.")


if __name__ == "__main__":
    main()
    physical_check()
