"""A threshold-one cell, adjacent private swaps, and the final FIRE bit.

Python 3.10+, standard library. The clock test and its singleton can trade places.
Inputs are 1-based signed clauses, a positive number of variables, and any list
of distinct variable indices to read after the activation bit.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import chain


def value(literal, assignment):
    return int(assignment[abs(literal)] != (literal < 0))


@dataclass(frozen=True)
class Event:
    name: str
    ports: frozenset


def event(name, *ports):
    assert ports and len(ports) == len(set(ports))
    return Event(name, frozenset(ports))


def play(events):
    """Simulate from zero. A 1 is FIRE (no write). A 0 writes the whole lesson."""
    state, response, gains, writers = set(), [], [], []
    for lesson in events:
        fire = bool(state & lesson.ports)
        response.append(int(fire))
        gains.append(0 if fire else len(lesson.ports))
        if not fire:
            state.update(lesson.ports)
            writers.append(lesson.name)
    return state, tuple(response), tuple(gains), frozenset(writers)


class History:
    def __init__(self, n, cnf, reads=()):
        self.n, self.cnf, self.reads = n, tuple(map(tuple, cnf)), tuple(reads)
        assert n > 0 and len(set(self.reads)) == len(self.reads)
        assert all(1 <= i <= n for i in self.reads)
        assert all(1 <= abs(l) <= n for c in self.cnf for l in c)
        # Inputs 1..n and the active flag n+1. A wire can be a signed literal.
        self.s = n + 1
        self.gates, self.rows = [], [(self.s, -i) for i in range(1, n + 1)]

        def gate(op, a, b):
            z = self.s + len(self.gates) + 1
            self.gates.append((op, a, b))
            if op == 'or':
                self.rows.extend([(-a, z), (-b, z), (a, b, -z)])
            else:
                self.rows.extend([(a, -z), (b, -z), (-a, -b, z)])
            return z

        def fold(op, children):
            if not children:
                return gate('and' if op == 'or' else 'or', 1, -1)  # empty disjunction is false, empty AND true
            z = children[0]
            for a in children[1:]:
                z = gate(op, z, a)
            return z

        self.y = fold('and', [fold('or', c) for c in self.cnf])
        self.rings = [[] for _ in range(self.s + len(self.gates) + 1)]
        sites, self.tests, self.clean, self.fixed = [], [], [], []

        def site(v, tag=False):
            i = len(sites)
            self.rings[v].append(i)
            sites.append((v, tag))
            if not tag:
                self.clean.append((v, (event(f'clear+{i}', f'P{i}'),
                                       event(f'clear-{i}', f'N{i}'))))
            return i

        def contact(l):
            i = site(abs(l))
            return f'P{i}' if l > 0 else f'N{i}'

        for j, row in enumerate(self.rows):
            self.tests.append(event(f'row{j}', *map(contact, row)))
        self.C = event('C', contact(-self.s), contact(self.y), 'd')
        self.D = event('D', 'd')
        self.tail = []
        self.tags = []
        for v in (self.s,) + self.reads:
            i = site(v, True)
            self.tags.append(i)
            self.tail.append(event(f'T{v}', f'r{i}'))
        self.pairs = [None] * len(sites)
        for v, ring in enumerate(self.rings[1:], 1):
            assert ring
            for j, i in enumerate(ring):
                h, past, here = f'h{i}', f'e{ring[j-1]}', f'e{i}'
                tag = sites[i][1]
                extras = () if tag else (f'N{i}',)
                a = event(f'zero{i}', h, past, *extras)
                b = event(f'one{i}', h, here, f'r{i}' if tag else f'P{i}')
                self.pairs[i] = (v, (a, b))
                self.fixed.extend([event(f'hub{i}', h), event(f'edge{i}', here)])
        self.npairs, self.nclean = len(self.pairs), len(self.clean)
        self.lessons = self.schedule([0] * (self.npairs + self.nclean))
        degree = Counter(chain.from_iterable(e.ports for e in self.lessons))
        self.ports = frozenset(degree)
        assert max(degree.values()) <= 3
        assert max(len(e.ports) for e in self.lessons) <= 3
        assert len({e.ports for e in self.lessons}) == len(self.lessons)
        assert {next(iter(e.ports)) for e in self.lessons if len(e.ports) == 1} == self.ports

    def labels(self, s, x):
        assert len(x) == self.n and all(i in (0, 1) for i in (*x, s))
        a = [0, *x, s]
        for op, u, v in self.gates:
            l, r = value(u, a), value(v, a)
            a.append((l | r) if op == 'or' else (l & r))
        return a

    def choices(self, a):
        # If v=0 its negative rail is full. Clear positive first, and conversely.
        return tuple(a[v] for v, _ in chain(self.pairs, self.clean))

    def schedule(self, choices, late=False):
        assert len(choices) == self.npairs + self.nclean
        out = []
        for j, (_, pair) in enumerate(self.pairs):
            k = choices[j]
            out.extend((pair[k], pair[1-k]))
        out.extend(self.tests)
        out.extend([self.D, self.C] if late else [self.C, self.D])
        for j, (_, pair) in enumerate(self.clean, self.npairs):
            k = choices[j]
            out.extend((pair[k], pair[1-k]))
        out.extend(self.fixed)
        out.extend(self.tail)
        return out

    def prefix(self, late=False):
        return ((0, 1) * self.npairs + (1,) * len(self.tests)
                + ((0, 1) if late else (1, 0)) + (0, 1) * self.nclean
                + (1,) * len(self.fixed))

    def replay(self, s, x, late=False):
        return play(self.schedule(self.choices(self.labels(s, x)), late))
