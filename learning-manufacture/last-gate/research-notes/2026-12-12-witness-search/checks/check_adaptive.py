"""Finite checks for Adaptive queries to whole batches. Python 3.10+."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from random import Random


def subsets(items):
    items = tuple(items)
    for k in range(len(items)+1):
        for s in combinations(items, k):
            yield frozenset(s)


def cells(rows, names):
    return frozenset(c for i in names for c in rows[i])


def greedy(rows, names):
    used = set()
    selected = []
    for i in sorted(names):
        if len(set(rows[i])) == len(rows[i]) and used.isdisjoint(rows[i]):
            used.update(rows[i])
            selected.append(i)
    return frozenset(selected)


def merged(rows, selected):
    labels = {c: -1-i for i in selected for c in rows[i]}
    return [tuple(labels.get(c,c) for c in e) for e in rows]


def check_selection():
    rng = Random(519)
    checked = repairs = 0
    # The finite analogue uses triples and strict expansion > 1 per row.
    for _ in range(500):
        rows = [tuple(rng.sample(range(13), 3)) for _ in range(7)]
        names = frozenset(range(7))
        def expands(r, group):
            return all(not j or len(cells(r,j)) > len(j) for j in subsets(group))
        if not expands(rows, names):
            continue
        selected = greedy(rows,names)
        rem = names - selected
        for omitted in subsets(rem):
            assert greedy(rows, names - omitted) == selected
            checked += 1
        joined = merged(rows, selected)
        bad = max(subsets(rem), key=lambda j: (len(j)-len(cells(joined,j)),len(j)))
        touched = cells(joined,bad)
        keep = frozenset(i for i in selected if -1-i not in touched)
        assert expands(merged(rows,keep), names-keep)
        repairs += keep != selected
    assert repairs > 0
    print(checked, "greedy omission tests and", repairs, "nontrivial repairs")


def check_local_probability():
    # A chain of ternary parity constraints. Each digit represents a cell.
    rows = [(0,1,2), (2,3,4), (4,5,6)]
    names = tuple(range(3))
    points = list(product(range(2),repeat=7))
    def answers(x):
        return tuple(sum(x[i] for i in row) % 2 for row in rows)
    fibers = {a: [x for x in points if answers(x)==a]
              for a in product(range(2),repeat=3)}
    assert {len(xs) for xs in fibers.values()} == {16}
    checks = 0
    for target in subsets(range(7)):
        # Score one is the small-instance analogue of six.
        j = max(subsets(names),
                key=lambda g: (len(g)-len(cells(rows,g)-target),len(g)))
        frozen = cells(rows,j) | target
        for others in subsets(set(names)-j):
            if others:
                assert len(cells(rows,others)-frozen) > len(others)
        for xs in fibers.values():
            freq = Counter(tuple(x[b] for b in sorted(frozen)) for x in xs)
            for multiplicity in freq.values():
                assert Fraction(multiplicity,len(xs)) == Fraction(2**len(j),2**len(frozen))
                checks += 1
    print(checks, "exact conditional cylinder probabilities")


def check_corners():
    # Each free block is two bits. A prescribed bit leaves one random bit.
    # A mixed term with coefficient one forces an odd corner sum, even
    # in the presence of arbitrary functions missing a block.
    rng = Random(722)
    count = 0
    for k in range(1,5):
        for _ in range(16):
            noise = [[rng.randrange(2) for _ in range(4**(k-1))] for j in range(k)]
            def value(state):
                out = int(all(x & 1 for x in state))
                for i in range(k):
                    rest = state[:i]+state[i+1:]
                    out ^= noise[i][sum(a << (2*j) for j,a in enumerate(rest))]
                return out
            assert sum(value(s) for s in product(range(4), repeat=k)) >= 2**k
            for high in product(range(2),repeat=2*k):
                total = 0
                for bits in product(range(2),repeat=k):
                    state = tuple(bit+2*high[2*i+bit] for i,bit in enumerate(bits))
                    total ^= value(state)
                assert total == 1
                count += 1
    print(count, "coupled difference cubes")


def check_adaptive():
    # The pin changes a four-way parity but no three-coordinate marginal.
    laws = {}
    for u in range(2):
        law = Counter()
        for a,b,c in product(range(4),repeat=3):
            x = (a,b,c,a^b^c^u)
            first = x[0]
            second = x[1+first%3]
            third = x[1+(first+1+second%2)%3]
            law[first,second,third] += 1
        laws[u] = law
    assert laws[0] == laws[1] and len(laws[0]) == 64
    print("64 equiprobable adaptive transcripts for both pins")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    check_selection()
    check_local_probability()
    check_corners()
    check_adaptive()
