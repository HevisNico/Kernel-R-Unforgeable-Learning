"""Parity coordinates, Boolean polynomials and the repository's M2 gates.

Only the test generators use signal names. Energy receives a public Recording.
In an affine form bit 0 is the constant and bits 1..n are linear coefficients.
Point coordinates instead occupy bits 0..n-1.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from types import SimpleNamespace
import sys

LIVED_BIT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LIVED_BIT / 'residual'))
from tables import Recording as Record, wire as wire_gates


def positions(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def bit(x):
    return x.bit_count() & 1


def add_all(values):
    out = 0
    for v in values:
        out ^= v
    return out


class GF:
    """Sparse binary echelon form. Rows have arbitrary XOR-valued RHS."""
    def __init__(self):
        self.rows = {}

    def reduce(self, a, b=0):
        while a:
            p = a.bit_length() - 1
            old = self.rows.get(p)
            if old is None:
                break
            a ^= old[0]
            b ^= old[1]
        return a, b

    def append(self, a, b=0):
        a, b = self.reduce(a, b)
        if a:
            self.rows[a.bit_length() - 1] = (a, b)
            return True
        return not b

    def point(self):
        z = 0
        for p in sorted(self.rows):
            a, b = self.rows[p]
            z |= (b ^ bit(a & z)) << p
        return z

    def full_reduce(self, a):
        # Linear section of the quotient by row space.
        kept = 0
        while a:
            p = a.bit_length() - 1
            if p in self.rows:
                a ^= self.rows[p][0]
            else:
                kept ^= 1 << p
                a ^= 1 << p
        return kept


class Energy:
    """For each parity solution z, four times the number of overfull ports
    equals constant + sum(c[u]*(-1)**dot(u,z)). The low bit in a form is
    its affine constant. Only this public description enters the search.
    """
    def __init__(self, rec):
        self.lessons = rec.order[:-1]
        self.at = {p: [] for p in sorted(rec.ports)}
        for i, s in enumerate(self.lessons):
            for p in s:
                self.at[p].append(i)
        blocked = set(rec.blocked)
        self.blocked = set(i for i, s in enumerate(self.lessons) if s in blocked)
        self.pairs = sorted({tuple(i for i in row if i in self.blocked)
                             for row in self.at.values()
                             if sum(i in self.blocked for i in row) == 2})
        system = GF()
        self.consistent = all(system.append(sum(1 << i for i in r), 1)
                              for r in self.at.values())
        if not self.consistent:
            return
        self.forms, self.n = [], 0
        for j in range(len(self.lessons)):
            if j in system.rows:
                a, b = system.rows[j]
                g = b ^ add_all(self.forms[i] for i in positions(a ^ (1 << j)))
            else:
                self.n += 1
                g = 1 << self.n
            self.forms.append(g)
        coeff = Counter()
        for f, s in zip(self.forms, self.lessons):
            coeff[f >> 1] += (1 if f & 1 else -1)*len(s)
        self.constant = sum(map(len, self.lessons)) - 2*len(self.at) + coeff.pop(0, 0)
        self.c = {u: a for u, a in coeff.items() if a}

    def x(self, i, z):
        f = self.forms[i]
        return (f & 1) ^ bit((f >> 1) & z)

    def value(self, z):
        return self.constant + signed_sum(self.c, self.c, z)

    def lift(self, z):
        return frozenset(t for i, t in enumerate(self.lessons) if self.x(i, z))

    def lifted(self, z):
        return tuple(self.x(i, z) for i in range(len(self.forms)))


def signed_sum(c, terms, z):
    return sum((-a if bit(u & z) else a) for u in terms for a in [c[u]])


# Polynomial terms are subsets of coordinates, stored as integer masks.
# XOR adds polynomials, OR of monomial masks multiplies modulo x*x = x.
ONE = frozenset((0,))
ZERO = frozenset()


def form(f):
    return frozenset([1 << i for i in positions(f >> 1)] + ([0] if f & 1 else []))


def val(f, z):
    return bit((f >> 1) & z) ^ (f & 1)


def mul(p, q):
    out = set()
    for a in p:
        for b in q:
            u = a | b
            if u in out:
                out.remove(u)
            else:
                out.add(u)
    return frozenset(out)


def evaluate(p, z):
    return sum((u & z) == u for u in p) & 1


def jacobian_row(p, d):
    """Affine difference p(z+d)+p(z), constant at bit 0."""
    result = 0
    for u in p:
        if not u:
            continue
        result ^= int(u & d == u)
        if u.bit_count() == 2:
            a = u & -u
            b = u ^ a
            if a & d:
                result ^= b << 1
            if b & d:
                result ^= a << 1
    return result


def independent(polys):
    piv = {}
    for p in polys:
        while p:
            a = max(p)
            if a not in piv:
                piv[a] = p
                break
            p = p ^ piv[a]
    return tuple(piv.values())


def defect_rows(E):
    errors = {}
    for port, row in E.at.items():
        if len(row) == 3:
            p = mul(form(E.forms[row[0]]), form(E.forms[row[1]]))
            if p:
                errors[port] = p
    return errors


def kernel(rows, n):
    """Basis of the kernel of a binary matrix."""
    mat = GF()
    for a in rows:
        mat.append(a)
    out = []
    keys = sorted(mat.rows)
    for i in range(n):
        if i not in mat.rows:
            v = 1 << i
            for p in keys:
                if bit(mat.rows[p][0] & v):
                    v ^= 1 << p
            out.append(v)
    return tuple(out)


def exact(E, z):
    return all(sum(E.x(i, z) for i in row) == 1 for row in E.at.values())


class Builder:
    """Collect labelled sums and delegate the actual wiring to residual/tables.py."""
    def __init__(self):
        self.one = 'unit'
        self.sums = []

    def plus(self, a, b, out):
        self.sums.append((a, b, out))

    def chain(self, length, start):
        y = start
        for i in range(1, length+1):
            h, nh, ny = ('h', i), ('not-h', i), ('not-y', i)
            a, b, c, u = (('tuple', i, j) for j in range(4))
            self.plus(h, nh, self.one)
            self.plus(y, ny, self.one)
            self.plus(a, b, nh)
            self.plus(c, u, h)
            self.plus(a, c, ny)
            self.plus(b, u, y)
            y = u
        return y

    def labelled(self):
        names = {self.one} | {v for gate in self.sums for v in gate}
        return wire_gates(SimpleNamespace(one=self.one, gates=self.sums, count=len(names)))

    def wire(self, shuffle=None):
        raw, _, _ = self.labelled()
        markers = raw.blocked[1:3]
        if shuffle is None:
            return raw, tuple(raw.order.index(s) for s in markers)
        writers, blocked = list(raw.writers[:-1]), list(raw.blocked)
        rng = Random(shuffle)
        rng.shuffle(writers)
        rng.shuffle(blocked)
        perm = list(range(len(raw.ports)))
        rng.shuffle(perm)

        def rename(s):
            return frozenset(perm[i] for i in s)

        rec = Record(map(rename, writers + blocked + [raw.last]))
        return rec, tuple(sorted(rec.order.index(rename(s)) for s in markers))


def product_chain(k, shuffle=None):
    """The designated flags b and y0 are complementary."""
    t = Builder()
    t.plus('b', 'y0', t.one)
    t.chain(k, 'y0')
    return t.wire(shuffle)


def graph_instance(n, edges, k=0, shuffle=None):
    """3-colouring, optionally decorated by the product chain on a colour."""
    t = Builder()
    for i in range(n):
        t.plus((i, 0), (i, 1), ('partial', i))
        t.plus(('partial', i), (i, 2), t.one)
    for i, j in edges:
        for a in range(3):
            t.plus((i, a), (j, a), ('edge', i, j, a))
    t.chain(k, (0, 1))
    return t.wire(shuffle)


def cycle(n):
    return [(i, (i+1) % n) for i in range(n)]


def pair_tables(n, shuffle=None):
    """All two-bit observations of n free bits. Charts are part of the gates."""
    t = Builder()
    for i in range(n):
        t.plus((i, 0), (i, 1), t.one)
    for i, j in combinations(range(n), 2):
        a, b, c, u = (('joint', i, j, s) for s in range(4))
        t.plus(a, b, (i, 0))
        t.plus(c, u, (i, 1))
        t.plus(a, c, (j, 0))
        t.plus(b, u, (j, 1))
    return t.wire(shuffle)
