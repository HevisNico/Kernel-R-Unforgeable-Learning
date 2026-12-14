"""Compile a fixed F3 arithmetic circuit into an indexed family of M2 orders.

Only the argument x changes between recordings. A varying lesson changes
one port as a function of one trit. The decoder is fixed before x is known.
Python 3.10+, standard library.
"""
from collections import defaultdict
from dataclasses import dataclass
from random import Random


class Bits:
    """A unit and integer sums a + b = c, with all signals Boolean."""

    def __init__(self):
        self.size = 0
        self.one, self.zero = self.new(), self.new()
        self.gates = [(self.one, self.zero, self.one)]
        self.pins = {}

    def new(self):
        self.size += 1
        return self.size - 1

    def total(self, terms, out=None):
        terms = list(terms)
        if not terms:
            return self.zero
        acc = terms[0]
        for j, b in enumerate(terms[1:], 1):
            c = out if out is not None and j == len(terms)-1 else self.new()
            self.gates.append((acc, b, c))
            acc = c
        return acc

    def input(self, number):
        rails = [self.new() for _ in range(3)]
        for a, c in enumerate((self.one, self.zero, self.zero)):
            # Route the c occurrence to rail (a + x[number]) mod 3.
            self.pins[len(self.gates)] = (number, a)
            self.gates.append((rails[a], self.zero, c))
        return rails

    def operation(self, left, right, op):
        table = [[self.new() for _ in range(3)] for _ in range(3)]
        outputs = [[], [], []]
        for i in range(3):
            self.total(table[i], left[i])
            self.total((row[i] for row in table), right[i])
            for j in range(3):
                residue = i+j if op == '+' else i*j
                outputs[residue % 3].append(table[i][j])
        return [self.total(terms) for terms in outputs]


def branch(n, circuit, target):
    """Trit i is input i. Each gate appends one trit. Test the final trit."""
    bits = Bits()
    trits = [bits.input(i) for i in range(n)]
    for op, i, j in circuit:
        if op not in ('+', '*') or not (0 <= i < len(trits) and 0 <= j < len(trits)):
            raise ValueError('Bad arithmetic gate')
        trits.append(bits.operation(trits[i], trits[j], op))
    bits.gates.append((trits[-1][target], bits.zero, bits.one))
    return bits


@dataclass
class Template:
    n: int
    base: tuple
    # Insertion order of blocked lessons is independent of the data.
    labels: dict
    switches: tuple
    changes: dict

    def order(self, x):
        """Return the public list of supports, without the decoding table."""
        if len(x) != self.n or any(v not in (0, 1, 2) for v in x):
            raise ValueError('Expected n trits')
        result = list(self.base)
        for pos, (i, choices) in self.changes.items():
            result[pos] = choices[x[i]]
        return tuple(result)


def compile_order(n, circuit, seed=87):
    """The circuit computes one trit on n inputs, with n positive."""
    if n < 1:
        raise ValueError('Expected an input')
    circuit = tuple(circuit)
    labels, equations, routes = [], [], {}

    def signal(index):
        labels.append(index)
        return len(labels)-1

    unit = signal(0)
    d = tuple(signal(i) for i in range(3))
    p = signal(0)
    equations += [((d[0], d[1]), (p,)), ((p, d[2]), (unit,))]
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        s = branch(n, circuit, i)
        plus = [signal(j) for _ in range(s.size)]
        minus = [signal(k) for _ in range(s.size)]
        for a, b in zip(plus, minus):
            equations.append(((a, d[k]), (b, d[j])))
        equations.append(((plus[s.one], d[k]), (unit,)))
        for number, (a, b, c) in enumerate(s.gates):
            if number in s.pins:
                index, offset = s.pins[number]
                routes[len(equations)] = (i, index, offset)
            equations.append(((plus[a], minus[b]), (plus[c], d[k])))

    return wire(n, labels, equations, routes, unit, d, seed)


def wire(n, labels, equations, routes, unit, d, seed):
    """Realize positive copies and optional input rotations on physical ports."""
    # A writer pair realizes equality of two sums. The common value
    # stays on the owner and never creates a new blocked target.
    owners, blocked = [], []
    tails, targets = defaultdict(list), {}

    def pair():
        t = 2*len(owners)+1
        owners.append((t, t+1))
        return t

    def attach(bit, port, tag=None):
        private = pair()
        blocked.append(((private, port), bit, tag))
        tails[bit].append([private+1])

    attach(unit, 0)
    for row, sides in enumerate(equations):
        t = pair()
        for side, inputs in enumerate(sides):
            for slot, bit in enumerate(inputs):
                tag = routes.get(row) if (side, slot) == (1, 0) else None
                if tag is not None:
                    targets[tag] = t+side
                attach(bit, t+side, tag)
    for copies in tails.values():
        for a, b in zip(copies, copies[1:]):
            t = pair()
            a.append(t)
            b.append(t+1)
    for bit, copies in tails.items():
        blocked.extend((ports, bit, None) for ports in copies)

    rng = Random(seed)
    perm = list(range(2*len(owners)+1))
    rng.shuffle(perm)
    rng.shuffle(owners)
    rng.shuffle(blocked)

    def rename(t):
        return frozenset(perm[u] for u in t)

    public = [rename(owner) for owner in owners]
    decoder, changes, representatives = {}, {}, {}
    for ports, bit, tag in blocked:
        pos = len(public)
        public.append(rename(ports))
        representatives.setdefault(bit, pos)
        decoder[pos] = labels[bit]
        if tag is not None:
            i, index, offset = tag
            options = tuple(rename((ports[0], targets[i, index, (offset+v) % 3]))
                            for v in range(3))
            assert public[pos] == options[0]
            changes[pos] = (index, options)
    public.append(rename([0]))
    return Template(n, tuple(public), decoder,
                    tuple(representatives[bit] for bit in d), changes)
