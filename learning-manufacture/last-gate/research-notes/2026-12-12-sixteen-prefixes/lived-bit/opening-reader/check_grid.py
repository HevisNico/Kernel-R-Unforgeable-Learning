"""One hidden grid at M2 scale. Build a witness only after the prediction."""
from random import Random

from check_repo import build, replay, scrambled
from families import grid
from reader import read, Work
from cnf import bit


def triples(formula, n):
    """Split long clauses into private chains. Retain a recipe for later replay."""
    out, recipe = [], []
    for c in formula:
        while len(c) > 3:
            n += 1
            out.append((c[0], c[1], n))
            recipe.append(c[:2])
            c = (-n,) + c[2:]
        out.append(c)
    return out, recipe


def confirm(l, o, formula, recipe, sign):
    # All cell inputs zero. Other marked groups are absent from this test.
    word = [0, sign] + [0]*131
    def true(x):
        return word[abs(x)] == int(x > 0)

    for a, b in recipe:
        word.append(int(not (true(a) or true(b))))
    writers = {f'A{sign}', f'N{sign}', ('T' if sign else 'F') + 'read'}
    writers.update(f'L{j}' for j in range(len(formula)+2))
    for j, c in enumerate(formula):
        k = next(i for i, x in enumerate(c) if true(x))
        writers.add(('B' if k else 'H') + str(j))
        writers.add(f'Q{j}.{k}')
        for i, x in enumerate(c):
            v = word[abs(x)]
            slot = f'{j}.{i}'
            writers.add(('T' if v else 'F') + slot)
            if i != k:
                writers.update(('Z' + slot, f'P{v}.' + slot))
    first = o[sign][:2]
    sequence = first + tuple(sorted(writers - set(first))) + tuple(
        sorted(l.keys() - writers - set(first) - {'D'}))
    assert len(sequence) == len(l)-1 and set(sequence) == l.keys() - {'D'}
    end, log = replay(l, sequence)
    assert end == frozenset().union(*l.values())
    assert {i for i, change in log if change} == writers


def large(sign):
    rng = Random(213 + sign)
    # Isolate one of the four independent marked grids by its input alphabet.
    source = [c for c in grid(sign, paired=True) if all(abs(x) <= 36 for x in c)]
    assert len(source) == 1451
    rng.shuffle(source)
    chain, recipe = triples([tuple(rng.sample(c, len(c))) for c in source], 132)
    assert len(chain) == 9016
    l, o = build(132 + len(recipe), chain)
    public = scrambled(l, o[0][:2], 910 + sign)
    assert len(l) == 198366 and len(set().union(*l.values())) == 180331
    w = Work()
    got = read(*public, w)
    del public
    assert got == sign and w.stop == 'signed sum' and w.signed_terms == 1451
    assert not w.visits and not w.learned and not w.remaining
    confirm(l, o, chain, recipe, got)
    print('Anonymous M2, 180331 ports, 198366 lessons, bit', got,
          'projected', w.projected, 'signed terms', w.signed_terms,
          'trials', w.visits, 'independent replay passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for sign in (0, 1):
        large(sign)
    all_chains, _ = triples(grid(5, paired=True), 132)
    w = Work()
    assert len(all_chains) == 36064 and bit(all_chains, 1, w) == 1
    assert w.stop == 'signed sum' and w.signed_terms == 1451 and not w.visits
    print('Four groups in 36064 triples. First mark recovered by signed sum.')
