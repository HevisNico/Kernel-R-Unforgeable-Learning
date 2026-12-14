"""Finite audit of the two algebraic ingredients. No asymptotic inference."""
from collections import Counter, defaultdict
from itertools import product


def run(x):
    """Four blocks, adaptive addresses, repeated queries, one trit of state.

    The unconditional reads include all six variables. Each block also
    reads a coordinate chosen from the data and the entry state.
    """
    state, transcript = 0, []
    visits = [set() for _ in x]
    for b, indices in enumerate(((0, 1), (2, 3), (4,), (5,))):
        for v in indices:
            visits[v].add(b)
        j = (x[indices[0]] + 2*state + b) % len(x)
        visits[j].add(b)
        state = (state + x[j] + x[indices[-1]]) % 3
        transcript.append(state)
    assert all(visits)
    return tuple(transcript), visits


def partition():
    paths = {x: run(x) for x in product(range(3), repeat=6)}
    total, nontrivial, predictions = 0, 0, 0
    for coloring in product(range(3), repeat=4):
        cells = defaultdict(list)
        cylinders = defaultdict(set)
        for x, (transcript, visits) in paths.items():
            colors = [{coloring[j] for j in blocks} for blocks in visits]
            a, b = [tuple(i for i, seen in enumerate(colors) if seen == {c})
                    for c in (0, 1)]
            fixed = tuple((i, t) for i, t in enumerate(x) if i not in a+b)
            cells[transcript, a, b, fixed].append(x)
            for red, foot, other in ((0, a, b), (1, b, a)):
                stem = tuple((i, v) for i, v in enumerate(x) if i not in other)
                # Store just the stem, even when different other-leg
                # choices give different paths in the omitted blocks.
                cylinders[transcript, red].add(stem)
                counts = [sum(coloring[j] == red for j in blocks) for blocks in visits]
                for ell in range(1, 5):
                    prediction = {i for i in range(6) if 2 not in colors[i] and counts[i] == ell}
                    first = {i for i in foot if len(visits[i]) != ell}
                    second = {i for i in range(6) if colors[i] == {0, 1} and counts[i] == ell}
                    assert prediction ^ set(foot) == first | second
                    predictions += 1
        for (transcript, a, b, fixed), points in cells.items():
            left = {tuple(x[i] for i in a) for x in points}
            right = {tuple(x[i] for i in b) for x in points}
            # Points have a common spine and are distinct. Equality of
            # cardinalities is equivalent to containing every splice.
            assert len(points) == len(left)*len(right)
            if min(len(left), len(right)) > 1:
                nontrivial += 1
            total += 1
        for stems in cylinders.values():
            # Explicitly expand each stem, including extensions that
            # might invalidate the proposed boundary transcript.
            covered = set()
            for stem in stems:
                pattern = dict(stem)
                values = [(pattern[i],) if i in pattern else range(3) for i in range(6)]
                for word in product(*values):
                    assert word not in covered
                    covered.add(word)
    assert nontrivial > 0
    print('All 729 inputs, 81 block colorings,', total, 'cells,',
          nontrivial, 'with both legs nontrivial,', predictions, 'predictions')


def moments():
    """Generator rows of a ternary [4,2,3] code. Every count is exact."""
    rows = [(1, 0), (0, 1), (1, 1), (1, 2)]
    vectors = list(product(range(3), repeat=2))
    assert min(sum((u*x+v*y) % 3 != 0 for u, v in rows)
               for x, y in vectors if x or y) == 3
    one = Counter(tuple(c*u*v % 3 for u in g for v in h)
                  for g, h in product(rows, repeat=2) for c in range(3))
    width, length = sum(one.values()), 5
    law = Counter({(0, 0, 0, 0): 1})
    for _ in range(length):
        more = Counter()
        for a, wa in law.items():
            for b, wb in one.items():
                more[tuple((x+y) % 3 for x, y in zip(a, b))] += wa*wb
        law = more
    assert sum(law.values()) == width**length
    for t in product(range(3), repeat=4):
        if not any(t):
            continue
        def hist(distribution):
            out = Counter()
            for a, w in distribution.items():
                out[sum(x*y for x, y in zip(a, t)) % 3] += w
            assert out[1] == out[2]
            return out[0]-out[1]
        assert 0 <= hist(one)*16 <= 7*width
        assert hist(law) == hist(one)**length
    # Number of nonzero null vectors in a two by two matrix, both ways.
    direct = by_rank = 0
    for (a, b, c, d), w in law.items():
        rank = 2 if (a*d-b*c) % 3 else int(any((a, b, c, d)))
        by_rank += (3**(2-rank)-1)*w
        direct += w*sum((x or y) != 0 and not (a*x+b*y) % 3 and not (c*x+d*y) % 3
                        for x, y in vectors)
    assert direct == by_rank
    print('All 80 nonzero matrix characters,', width**length,
          'weighted samples, null-vector count', direct)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    partition()
    moments()
