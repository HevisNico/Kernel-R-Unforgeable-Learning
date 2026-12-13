"""Incognito grid instances from the repository and independent identity checks."""
from pathlib import Path
from random import Random
import sys

from affine import flat
from cnf import guards
from signals import detect, verify


def check():
    here = Path(__file__).resolve().parent
    regressions = here.parents[1]
    sys.path.insert(0, str(regressions / 'abstentions'))
    from families import grid

    rng = Random(213)
    counts, signed, mixed = set(), 0, 0
    for target in range(16):
        # The reader is given no grid, axis tags, grouping of a pair or target.
        f = grid(target, paired=True)
        perm = list(range(5, 133))
        rng.shuffle(perm)
        rename = list(range(5)) + [i * rng.choice((-1, 1)) for i in perm]
        rng.shuffle(f)
        clauses = [tuple(rename[abs(x)] * (1 if x > 0 else -1)
                         for x in rng.sample(c, len(c))) for c in f]
        g = guards(clauses)
        assert len(g) == len(clauses) == 5804
        found = detect(g, (2, 4, 8, 16))
        assert len(found) == 4
        for key, (b, proof) in found.items():
            assert verify(g, key, b, proof)
            assert not verify(g, key, 1-b, proof)
            assert b == int(bool(target & (key >> 1)))
            counts.add(len(proof))
            signed += 1
        if target in (5, 10):
            # Also mix every cell coordinate by invertible binary row operations.
            forms = [1 << i for i in range(133)]
            for _ in range(1600):
                i, j = rng.sample(range(5, 133), 2)
                forms[i] ^= forms[j]
            def mix(e):
                return forms[e.bit_length()-1] ^ (e & 1)
            transformed = {flat(mix(e) for e in c) for c in g}
            observed = detect(transformed, (2, 4, 8, 16))
            assert len(observed) == 4
            for key, (b, proof) in observed.items():
                assert verify(transformed, key, b, proof)
                assert b == int(bool(target & (key >> 1)))
                mixed += 1
    print('Paired grids: 16 shuffled targets, 5804 clauses each,', signed,
          'certified marks. Terms per proof:', sorted(counts))
    print('Same test after a dense invertible change of variables:', mixed, 'certified marks.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check()
