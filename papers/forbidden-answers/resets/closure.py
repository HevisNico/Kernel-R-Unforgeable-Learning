"""Degree-four calculations for the small controls. All arithmetic is mod 3."""

from itertools import combinations
from math import comb

from moments import Row, ZERO


def tree_paths(g):
    """Use one sign variable per oriented tree edge."""
    root = max(range(len(g)), key=lambda i: len(g[i]))
    paths = {root: 0}
    queue = [root]
    for i in queue:
        for j in sorted(g[i], key=lambda j: (-len(g[j]), j)):
            if j not in paths:
                paths[j] = paths[i] | (1 << (len(paths) - 1))
                queue.append(j)
    assert len(paths) == len(g)
    return paths


def bits(x):
    while x:
        i = x.bit_length() - 1
        yield i
        x ^= 1 << i


class Closure:
    """Degree-ordered echelon basis in square-free sign monomials."""

    def __init__(self, g):
        self.paths = tree_paths(g)
        self.n = len(g) - 1
        self.signs = [1 << i for i in range(self.n)]
        self.masks = [sum(t) for d in range(5) for t in combinations(self.signs, d)]
        self.index = {mask: i for i, mask in enumerate(self.masks)}
        self.cutoff = len(self.masks) - comb(self.n, 4)
        self.basis = {}
        self.todo = []
        self.edges = [self.square(i, j) - Row(1) for i in range(len(g))
                      for j in sorted(g[i]) if i < j]
        for q in self.edges:
            self.insert(q)

    def difference(self, i, j):
        p, q = self.paths[i], self.paths[j]
        return Row(*(sum(1 << self.index[s] for s in self.signs if mask & s)
                     for mask in (p & ~q, q & ~p)))

    def square(self, i, j):
        p, q = self.paths[i], self.paths[j]
        terms = [s for s in self.signs if (p ^ q) & s]
        row = (ZERO, Row(1), Row(0, 1))[len(terms) % 3]
        for s, t in combinations(terms, 2):
            pair = Row(1 << self.index[s | t])
            row += -pair if bool(p & s) == bool(p & t) else pair
        return row

    def reduce(self, row):
        while row != ZERO:
            k = (row.pos | row.neg).bit_length() - 1
            if row.neg.bit_length() == k + 1:
                row = -row
            if k not in self.basis:
                return k, row
            row -= self.basis[k]
        return None, ZERO

    def insert(self, row):
        k, reduced = self.reduce(row)
        if k is not None:
            self.basis[k] = reduced
            if k < self.cutoff:
                self.todo.append(k)

    def contains(self, row):
        return self.reduce(row)[0] is None

    def multiply(self, row, mask):
        # z_i^2 = 1, so multiplying two sign monomials toggles bits.
        return Row(*(sum(1 << self.index[self.masks[i] ^ mask] for i in bits(part))
                     for part in row))

    def sweep(self):
        """One span of the input equations times every monomial of degree <= 2."""
        for mask in self.masks:
            if mask.bit_count() > 2:
                break
            for q in self.edges:
                if q != ZERO:
                    self.insert(self.multiply(q, mask))

    def saturate(self):
        """Process each new pivot of degree <= 3, including cancellations."""
        for k in self.todo:
            for sign in self.signs:
                self.insert(self.multiply(self.basis[k], sign))
            if 0 in self.basis:
                break
