"""Exhaustive truth-table checks for a circuit with a prescribed cut.

One bit of a Python integer per input. The table-to-DNF step is deliberately
exponential here. The size argument in README.md starts from circuits instead.
"""

from functools import cache


def subsets(mask):
    full = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & full


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def table(rows):
    return sum(1 << x for x in rows)


def bit(mask, i):
    return (mask >> i) & 1


class Cube:
    def __init__(self, n):
        assert n >= 3 and n & (n + 1) == 0
        self.n = n
        self.r = n.bit_length() - 1
        self.top = (1 << n) - 1
        self.rows = range(self.top + 1)
        self.ones = (1 << len(self.rows)) - 1
        self.odd = table(x for x in self.rows if x.bit_count() % 2)
        self.edges = [(x, x | (1 << i)) for x in self.rows for i in bits(self.top ^ x)]
        self.pos = [table(x for x in self.rows if bit(x, i)) for i in range(n)]

    def valid(self, good, cut):
        if cut & ~good or (good & 1 and not cut & 1) or bit(cut, self.top):
            return False
        return all(not bit(cut, x) or not bit(good ^ cut, y) for x, y in self.edges)

    def drops(self, f):
        d = [0] * len(self.rows)
        for x, y in self.edges:  # Numeric order is topological.
            d[y] = max(d[y], d[x] + (bit(f, x) > bit(f, y)))
        return d[-1]

    def extract(self, f, negations):
        assert len(negations) == self.r
        return table(x for x in bits(f ^ self.odd)
                     if bit(f, x) + sum((1 - bit(z, x)) << (self.r - i)
                                        for i, z in enumerate(negations)) > x.bit_count())

    @cache
    def threshold(self, k, variables):
        """At least k of the indicated inputs, using only AND and OR."""
        if k <= 0:
            return self.ones
        if k > variables.bit_count():
            return 0
        i = next(bits(variables))
        rest = variables ^ (1 << i)
        return self.threshold(k, rest) | (self.pos[i] & self.threshold(k - 1, rest))

    def band(self, truth, k):
        """Synthesize H_k using monotone substitutes for negative literals."""
        def dnf(negative, fixed=None):
            out = 0
            for x in bits(truth):
                if fixed is not None and bit(x, fixed):
                    continue
                term = self.ones
                for j, pos in enumerate(self.pos):
                    if j != fixed:
                        term &= pos if bit(x, j) else negative[j]
                out |= term
            return out

        substitutes = []
        for i in range(self.n):
            rest = self.top ^ (1 << i)
            on_layer = [self.threshold(k - 1, rest & ~(1 << j)) for j in range(self.n)]
            test = self.threshold(k - 1, rest) & dnf(on_layer, fixed=i)
            substitutes.append(self.threshold(k, rest) | test)
        result = dnf(substitutes)
        assert result == truth
        return result

    def synthesize(self, f, cut):
        """Return the input signals of the NOT gates, in topological order."""
        good = f ^ self.odd
        assert self.valid(good, cut)
        height = [x.bit_count() + 2 * bit(cut, x) - bit(good, x) for x in self.rows]
        assert 0 <= min(height) and max(height) <= self.n
        assert all(height[x] <= height[y] for x, y in self.edges)
        tests = {k: self.band(table(x for x in self.rows if height[x] >= k), k)
                 for k in range(1, self.n + 1)}
        inverted = []
        for b in reversed(range(self.r + 1)):
            signal = 0
            for p in range(1 << (self.r - b)):
                term = tests[(2 * p + 1) << b]
                for i, wire in enumerate(inverted):
                    if not bit(p, self.r - b - 1 - i):
                        term &= wire
                signal |= term
            if b:
                inverted.append(self.ones ^ signal)  # The only NOT gates.
        assert signal == f
        assert self.extract(f, inverted) == cut
        return [self.ones ^ z for z in inverted]
