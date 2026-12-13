"""Compile a 3-CNF to a reference with pair writers and disjoint blocked conflicts.

The integer signal names and tuple witnesses support independent tests. None of
that information is given to the public selector. Python 3.10+, standard library.
"""

from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'safe-deletion'))
from safe_deletion import Recording


def signed_matrix(rows, p=3):
    """Sign the two off-diagonal entries per row while preserving invertibility.

    Start with I and maintain its inverse by rank-one updates over the prime field.
    The input lists two indices different from each other and the diagonal.
    """
    n = len(rows)
    inv = [[int(i == j) for j in range(n)] for i in range(n)]
    matrix = []
    for i, (j, k) in enumerate(rows):
        if len({i, j, k}) != 3 or not (0 <= j < n and 0 <= k < n):
            raise ValueError('Each row needs three distinct indices')
        line = [(i, 1)]
        for col in (j, k):
            sign = 1 if (1 + inv[col][i]) % p else -1
            scale = sign * pow(1 + sign * inv[col][i], -1, p) % p
            v = inv[col][:]
            for r in inv:
                multiple = r[i] * scale % p
                if multiple:
                    r[:] = [(a - multiple * b) % p for a, b in zip(r, v)]
            line.append((col, sign))
        matrix.append(tuple(line))
    return matrix


class Tables:
    """One signal per value, one per allowed tuple and binary partial sums."""

    def __init__(self):
        self.one = 0
        self.count = 1
        self.gates = []
        self.values = {}
        self.tables = []

    def fresh(self):
        self.count += 1
        return self.count - 1

    def total(self, terms, target):
        terms = list(terms)
        if len(terms) < 2:
            raise ValueError('Need at least two alternatives per marginal')
        acc = terms[0]
        for j in range(1, len(terms)):
            out = target if j == len(terms)-1 else self.fresh()
            self.gates.append((acc, terms[j], out))
            acc = out

    def domain(self, key, size):
        if key in self.values:
            raise ValueError('Repeated domain')
        self.values[key] = [self.fresh() for _ in range(size)]
        self.total(self.values[key], self.one)

    def relation(self, keys, allowed):
        options = {t: self.fresh() for t in allowed}
        self.tables.append((keys, options))
        for pos, key in enumerate(keys):
            for value, signal in enumerate(self.values[key]):
                self.total((t for row, t in options.items() if row[pos] == value), signal)

    def evaluate(self, assignment):
        """Lift a domain assignment, checking every marginal and partial sum."""
        bits = [None] * self.count
        bits[self.one] = 1
        for key, rails in self.values.items():
            value = assignment[key]
            if not 0 <= value < len(rails):
                raise ValueError('Value outside the domain')
            for j, signal in enumerate(rails):
                bits[signal] = int(j == value)
        for keys, options in self.tables:
            chosen = tuple(assignment[key] for key in keys)
            if chosen not in options:
                raise ValueError('False relation')
            for row, signal in options.items():
                bits[signal] = int(row == chosen)
        for a, b, c in self.gates:
            total = bits[a] + bits[b]
            if total > 1 or bits[c] not in (None, total):
                raise ValueError('Inconsistent partial sum')
            bits[c] = total
        return bits


def compile_formula(n, clauses, matrix, p=3):
    """Use one independent matrix copy for each occurrence. The tap is column 0."""
    t = Tables()
    for i in range(1, n+1):
        t.domain(i, 2)
    for j, clause in enumerate(clauses):
        if len(clause) != 3 or len(set(map(abs, clause))) != 3:
            raise ValueError('Use three distinct variables in each clause')
        local = []
        for pos, literal in enumerate(clause):
            y = ('occ', j, pos)
            local.append(y)
            t.domain(y, 2)
            fields = [('field', j, pos, v) for v in range(len(matrix))]
            for key in fields:
                t.domain(key, p)
            for row in matrix:
                keys = tuple(fields[i] for i, _ in row)
                coeff = tuple(b for _, b in row)
                t.relation(keys, (v for v in product(range(p), repeat=3)
                                  if sum(a*b for a, b in zip(v, coeff)) % p == 0))
            t.relation((abs(literal), y, fields[0]),
                       ((x, x ^ int(w != 0), w) for x in range(2) for w in range(p)))
        t.relation(tuple(local), (v for v in product(range(2), repeat=3)
                                  if any(b == (lit > 0) for b, lit in zip(v, clause))))
    return t


def wire(t):
    """Each gate a+b=c has a reference pair with alternatives a,b and c.

    One blocked leaf per incidence. For each signal, link the leaves to a path
    of blocked lessons by private reference pairs. D supplies the constant one.
    """
    writers, leaves, nodes = [], [], []
    private = defaultdict(list)

    def pair(signal):
        u = 1 + 2 * len(writers)
        writers.append(frozenset((u, u+1)))
        if signal is not None:
            private[signal].append(writers[-1])
        return u, u+1

    def leaf(s, port):
        a, b = pair(s)
        leaves.append((frozenset((port, a)), s))
        return [b]

    paths = defaultdict(list)
    paths[t.one].append(leaf(t.one, 0))
    outputs = {}
    for a, b, c in t.gates:
        left, right = pair(None)
        outputs[writers[-1]] = c
        for signal, port in ((a, left), (b, left), (c, right)):
            paths[signal].append(leaf(signal, port))
    for signal, chain in paths.items():
        for i in range(1, len(chain)):
            u, v = pair(signal)
            chain[i-1].append(u)
            chain[i].append(v)
        nodes.extend((frozenset(row), signal) for row in chain)
    assert len(paths) == t.count
    blocked = dict(leaves + nodes)
    assert len(blocked) == len(leaves) + len(nodes)
    record = Recording([*writers, *blocked, {0}])
    assert record.blocked == tuple(blocked)
    source = {w: s for s, edges in private.items() for w in edges}
    source.update(outputs)
    return record, blocked, source


def lift(bits, blocked, source):
    return {w for w, c in source.items() if not bits[c]} | {u for u, s in blocked.items() if bits[s]}
