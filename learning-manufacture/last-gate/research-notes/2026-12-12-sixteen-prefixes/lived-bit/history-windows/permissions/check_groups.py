"""Test nonconstant groups, the predicted locus of changes and the strike count."""
from itertools import product
from random import Random
from linear_rows import Family, compile_cells, witness


def sat(f, word):
    return all(any(word[abs(i)-1] == (i > 0) for i in row) for row in f)


def groups():
    rng = Random(23)
    for d, length in [(0, 3), (1, 2)]:
        f = Family(d, 1)
        paths = [f.top]
        for g in f.basis:
            paths += [p ^ g for p in paths]
        base = [[f.product(1, [rng.randrange(1 << len(f.noise))])
                 for _ in range(length)] for _ in range(8)]
        cells, maker, wiring = compile_cells(f, base)
        i, word = witness(f, base, maker, wiring)
        assert i == 0 and [j for j, c in enumerate(cells) if sat(c, word)] == [0]
        closed, _, _ = compile_cells(f, [[f.all]*length for _ in range(8)])
        checked = 0
        for cf, cg in zip(cells, closed, strict=True):
            for a, b in zip(cf, cg, strict=True):
                if a != b:
                    assert len(a) == len(b) == 1
                    assert a[0] < 0 and b[0] < 0
                    assert word[abs(a[0])-1] == word[abs(b[0])-1] == 0
                    checked += 1
        assert checked
        trials = 0
        for j, col in product(range(8), range(length)):
            varied = [g[:] for g in base]
            varied[j][col] = f.all ^ rng.choice(paths)
            cnfs, m, w = compile_cells(f, varied)
            key, answer = witness(f, varied, m, w)
            assert m.n == maker.n and key == j+1
            assert [i for i, c in enumerate(cnfs) if sat(c, answer)] == [key]
            trials += 1
        print(f'N={f.n}, L={length}: {maker.n} variables. {trials} single path changes,',
              checked, 'changed literals keep their old truth value.')


def strikes():
    # A hit rules out at least two of the eight nonzero cells.
    # Enumerate reachable unions of pairwise disjoint two-element sets.
    pairs = [i for i in range(256) if i.bit_count() == 2]
    states = {0}
    for size in range(1, 6):
        states = {i | p for i in states for p in pairs if i & p == 0}
        assert bool(states) == (size <= 4)
    print('Four disjoint correct pairs can fit. Five cannot.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    groups()
    strikes()
