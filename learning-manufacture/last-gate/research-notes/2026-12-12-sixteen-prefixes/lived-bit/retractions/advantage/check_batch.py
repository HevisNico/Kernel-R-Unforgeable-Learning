"""Small independent checks for modular circuits and the one-batch decoder."""
from itertools import product
from random import Random

from batch import active, project, plan, decode, combine, request
from check_cycle import check_pins, test_shape


def dot(a, z, p):
    return sum(x*y for x, y in zip(a, z, strict=True)) % p


def check_projection():
    # Keep one copy of each physical query. Pin both input variables,
    # then only the edge with the true modular sum may be open.
    p = 3
    a = (2, 2)
    for word in product(range(2), repeat=2):
        t = combine([project(p, a, [], j, prefix=word) for j in range(p)])
        test_shape(t, t.base)
        y = dot(a, word, p)
        for j in range(p):
            chosen = active(p, j)
            cover = check_pins(t, t.base, chosen)
            assert (cover is not None) == (j == y)
            if cover is not None:
                assert all(pos in cover for pos, k in t.labels.items() if k in chosen)
    assert request(3, (2,), [(1,)], lambda order: -1) == 0
    print('Physical modular projection checked on four words and all three open-edge choices')


def check_means():
    cases = 0
    for p in (3, 5, 7):
        sets = [active(p, y) for y in range(p)]
        for y, j in product(range(p), repeat=2):
            for slope in (1, -1):
                assert sum(j not in sets[(y+slope*u) % p] for u in range(p)) == (p+1)//2
                cases += 1
    print('Wrong-bit score averaged over shifts for', cases, 'label, value and sign triples')


def check_decoder():
    rng = Random(87)
    count = 0
    for p in (3, 5):
        for z in product(range(2), repeat=2):
            clauses = [(i+1 if bit else -i-1,) for i, bit in enumerate(z)]
            queries = list(plan(len(z), p, rng.randrange))
            assert len(queries) == len(z)*p**3
            # A perfect switch selector may return any of the safe labels.
            rows = []
            for i, t, u, a in queries:
                y = dot(a, z, p)
                label = rng.choice([j for j in range(p) if j not in active(p, y)])
                rows.append((i, t, u, label))
            assert decode(len(z), p, clauses, rows) == z
            assert decode(len(z), p, [()], rows) is None
            count += 1
    print('Batch list recovery verified on', count, 'seeded transcripts and rejected empty clauses')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_projection()
    check_means()
    check_decoder()
