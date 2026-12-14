"""Odd-cycle reduction for free-order M2. Python 3.10+, standard library.

The test harness and the reduction can see the labels. A proposed selector
only gets an ordinary list of ordered supports, including the final writer.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'reads'))
from wiring import Bits, wire


def active(p, i):
    """Switch indices forced to one when edge i is the sole uncovered edge."""
    return frozenset((i + a) % p for a in range(2, p, 2))


def scores(weights):
    """One lower bound on failure mass per possible sole feasible branch.

    Weights may be unnormalized counts. Each entry is covered (p-1)/2 times.
    """
    p = len(weights)
    if p < 3 or p % 2 == 0:
        raise ValueError('Need an odd number of labels')
    return [sum(weights[j] for j in active(p, i)) for i in range(p)]


def combine(systems, n=0, seed=87):
    """One activation system per cycle edge, including infeasible systems."""
    p = len(systems)
    if p < 3 or p % 2 == 0:
        raise ValueError('Need at least three branches in an odd cycle')
    labels, equations, routes = [], [], {}

    def signal(label):
        labels.append(label)
        return len(labels)-1

    unit = signal(0)
    switches = [signal(j) for j in range(p)]
    for i, s in enumerate(systems):
        j = (i+1) % p
        a, b = switches[i], switches[j]
        # Both sides of a physical pair are Boolean sums. This enforces
        # a+b <= 1 without adding an output to the blocked catalogue.
        equations.append(((a, b), (a, b)))
        plus = [signal(i) for _ in range(s.size)]
        minus = [signal(j) for _ in range(s.size)]
        for x, y in zip(plus, minus):
            equations.append(((x, b), (y, a)))
        equations.append(((plus[s.one], b), (unit,)))
        for number, (x, y, z) in enumerate(s.gates):
            if number in s.pins:
                index, offset = s.pins[number]
                routes[len(equations)] = (i, index, offset)
            equations.append(((plus[x], minus[y]), (plus[z], b)))
    return wire(n, labels, equations, routes, unit, switches, seed)


def pair(s):
    rails = (s.new(), s.new())
    s.gates.append((*rails, s.one))
    return rails


def disjunction(s, x, y):
    """The unique joint table of two one-hot Boolean values."""
    a, b, c, d = (s.new() for _ in range(4))
    high = s.new()
    s.gates.extend([(a, b, x[0]), (c, d, x[1]),
                    (a, c, y[0]), (b, d, y[1]), (a, high, s.one)])
    return a, high


def formula(n, clauses, prefix=()):
    """Build a CNF predicate, retaining the inputs for further constraints."""
    s = Bits()
    bits = [pair(s) for _ in range(n)]
    if len(prefix) > n or any(v not in (0, 1) for v in prefix):
        raise ValueError('Invalid prefix')
    for i, v in enumerate(prefix):
        s.gates.append((bits[i][v], s.zero, s.one))
    for clause in clauses:
        if not clause:
            s.gates.append((s.one, s.one, s.one))
            continue
        terms = []
        for v in clause:
            if not 1 <= abs(v) <= n:
                raise ValueError('Invalid literal')
            rails = bits[abs(v)-1]
            terms.append(rails if v > 0 else rails[::-1])
        result = terms[0]
        for x in terms[1:]:
            result = disjunction(s, result, x)
        s.gates.append((result[1], s.zero, s.one))
    return s, bits


def cnf(n, clauses, prefix=()):
    """Build the predicate for satisfying assignments with this prefix."""
    return formula(n, clauses, prefix)[0]


def accepts(word, clauses):
    return all(any(word[abs(v)-1] == int(v > 0) for v in clause)
               for clause in clauses)


def prune(n, clauses, p, distribution):
    """An explicit-distribution reduction. The last argument maps the
    ordered supports to exact nonnegative weights on blocked indices.
    For the randomized reduction use empirical counts with fresh samples.
    """
    if p < 3 or p % 2 == 0:
        raise ValueError('Expected odd p >= 3')
    prefixes = [()]
    for _ in range(n):
        prefixes = [u+(bit,) for u in prefixes for bit in (0, 1)]
        while len(prefixes) >= p:
            order = combine([cnf(n, clauses, u) for u in prefixes[:p]])
            mass = [0]*p
            for pos, w in distribution(order.base).items():
                if pos not in order.labels or w < 0:
                    raise ValueError('Expected weights on blocked indices')
                mass[order.labels[pos]] += w
            if not sum(mass):
                raise ValueError('Zero total weight')
            score = scores(mass)
            del prefixes[max(range(p), key=score.__getitem__)]
    return next((u for u in prefixes if accepts(u, clauses)), None)
