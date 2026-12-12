"""Independent verification via row dependencies and direct table evaluation."""
from itertools import combinations_with_replacement, product
from pathlib import Path
from math import comb
import json


def must(test):
    if not test:
        raise ArithmeticError('independent check failed')


def relation_mask(g, h):
    # Instead of testing unit-vector membership by column elimination,
    # find all pivot-row dependencies. Their union is the unexposed set.
    piv = {}
    covered = 0
    for i in range(16):
        entries = [1] + [(i >> j) & 1 for j in range(4)] + [(g >> i) & 1, (h >> i) & 1]
        row = sum((x & y) << k for k, (x, y) in enumerate(combinations_with_replacement(entries, 2)))
        witness = 1 << i
        while row:
            key = row & -row
            if key not in piv:
                piv[key] = row, witness
                break
            before, support = piv[key]
            row ^= before
            witness ^= support
        if not row:
            covered |= witness
    return len(piv), covered


def verify():
    with Path(__file__).with_name('cubic63.json').open(encoding='utf-8') as f:
        polynomials = json.load(f)
    names = [name + str(j) for name in 'gh' for j in range(16)]
    polys = {int(i): [sum(1 << names.index(x) for x in set(mon)) for mon in terms]
             for i, terms in polynomials.items()}
    must(set(polys) == {0, 1, 2, 4})
    must(all(m.bit_count() <= 3 for terms in polys.values() for m in terms))
    affine = {sum((((i & a).bit_count() + b) % 2) << i for i in range(16))
              for a, b in product(range(16), range(2))}
    with Path(__file__).with_name('quadratic_dual63.json').open(encoding='utf-8') as f:
        dual = {int(i): lst for i, lst in json.load(f).items()}
    must(set(dual) == set(range(16)))
    usable = {}
    count = good = 0
    # Compute relation masks independently, then check all four polynomials
    # on each row pair directly as a parity of subset tests.
    for g in {x & y for x in affine for y in affine}:
        extended = affine | {f ^ g for f in affine}
        for h in {x & y for x in extended for y in extended}:
            count += 1
            r, covered = relation_mask(g, h)
            if covered in (0, 65535):
                continue
            must(r == 14 and covered.bit_count() == 12)
            good += 1
            p = g | (h << 16)
            usable[p] = covered
            total = 0
            for i, terms in polys.items():
                value = sum((p & m) == m for m in terms) % 2
                must(not value or (covered >> i & 1))
                total ^= value
            must(total == 1)
    must((count, good) == (77184, 16800))
    print('Independent row check passed', count, 'pairs,', good, 'usable')
    # Each list uses usable pairs exposing the designated point. Check
    # every degree <= 2 evaluation via the symmetric outer product.
    values = []
    for i, lst in dual.items():
        must(len(lst) % 2 == 1)
        total = 0
        for p in lst:
            must(p in usable and not (usable[p] >> i & 1))
            g, h = p & 65535, p >> 16
            v = p | (g & h) << 32 | 1 << 48
            total ^= sum(v << (49*k) for k in range(49) if v >> k & 1)
        values.append(total)
    must(len(set(values)) == 1)
    print('Dual verified on 16 odd lists and all 49 x 49 entries')
    for k in range(10):
        a = 1 << k
        for j in range(a):
            must(comb(2*a-1-j, a-j) % 2 == int(j == 0))
    print('Packet multiplicities checked at 1023 parameter pairs')


if __name__ == '__main__':
    verify()
