"""Reproduce the exact degree-three certificate and degree-two obstruction.

Python 3.10+ standard library. Run with --write PATH to save a JSON certificate
or --check PATH to verify one directly by evaluating its monomials. Each of the
32 variable names g0..g15, h0..h15 denotes a truth-table bit. A monomial is a
list of distinct variable names. An empty list denotes the constant one.
"""
from itertools import combinations, combinations_with_replacement
from collections import Counter
import argparse
import json

POINTS = range(16)
ONE = 65535
UNITS = (1, 2, 4, 8)
X = [sum(1 << i for i in POINTS if i & b) for b in UNITS]
NAMES = [letter + str(i) for letter in 'gh' for i in POINTS]
TARGETS = (0, 1, 2, 4)


def check(test):
    if not test:
        raise ArithmeticError('certificate failed')


def add(basis, column, tag=0):
    """Insert a vector. Return a dependency tag on reduction to zero."""
    while column:
        k = column.bit_length() - 1
        if k not in basis:
            basis[k] = (column, tag)
            return None
        a, t = basis[k]
        column ^= a
        tag ^= t
    return tag


def inspect(g, h):
    pivots = {}
    for a, b in combinations_with_replacement([ONE, *X, g, h], 2):
        add(pivots, a & b)
    if len(pivots) == 16:
        return 16, ONE
    exposed = sum(1 << i for i in POINTS if add(pivots.copy(), 1 << i) is not None)
    return len(pivots), exposed


def check_detectors(g, h, plane):
    def val(i):
        return g >> i & 1
    B = [sum(b for b in UNITS if val(0) ^ val(a) ^ val(b) ^ val(a ^ b))
         for a in UNITS]
    def apply(t):
        return sum(1 << k for k, row in enumerate(B) if (row & t).bit_count() & 1)
    kernel = {i for i in POINTS if not apply(i)}
    origin = (plane & -plane).bit_length() - 1
    check(len(kernel) == 4 and kernel == {i ^ origin for i in POINTS if plane >> i & 1})
    moments = []
    for x in X:
        r = x & h
        u = r.bit_count() & 1
        v = sum(1 << k for k, y in enumerate(X) if (r & y).bit_count() & 1)
        moments.append((u, v))
    check(any(u for u, v in moments))
    for u, v in moments:
        check(not apply(v ^ (origin if u else 0)))
    # These conditions imply that the 16 quadratic tests vanish jointly
    # precisely on the four exposed points.


def pairs():
    affine = {0, ONE}
    for x in X:
        affine |= {x ^ a for a in affine}
    first = {a & b for a in affine for b in affine}
    check(len(affine) == 32 and len(first) == 172)
    hist = Counter()
    tables = []
    for g in sorted(first):
        forms = affine | {g ^ a for a in affine}
        for h in sorted({a & b for a in forms for b in forms}):
            rk, plane = inspect(g, h)
            hist[rk, plane.bit_count()] += 1
            if plane and rk < 16:
                check(rk == 14 and plane.bit_count() == 4)
                check_detectors(g, h, plane)
                tables.append((g, h, plane))
    check(sum(hist.values()) == 77184 and len(tables) == 16800)
    print('Distinct pairs', sum(hist.values()), 'usable', len(tables))
    print('Histogram (rank, exposure count)', sorted(hist.items()))
    return tables


def transpose(tables):
    functions = [sum(1 << j for j, p in enumerate(tables) if p[k] >> i & 1)
                 for k in (0, 1) for i in POINTS]
    masks = [sum(1 << j for j, p in enumerate(tables) if p[2] >> i & 1)
             for i in POINTS]
    return (1 << len(tables)) - 1, functions, masks


def features(full, functions, degree):
    # All columns are evaluations on the usable table pairs.
    piv = {}
    keep = []
    names = []
    for k in range(degree + 1):
        for mon in combinations(range(len(functions)), k):
            v = full
            for i in mon:
                v &= functions[i]
            if add(piv, v) is None:
                keep.append(v)
                names.append(mon)
    check(keep[0] == full)
    return keep, names


def partition(full, functions, masks, degree, target, save_dual=None):
    basis, mons = features(full, functions, degree)
    n = len(basis)
    union, local = {}, []
    for j, i in enumerate(target):
        reduced = {}
        for q, v in enumerate(basis):
            relation = add(reduced, v & masks[i], 1 << q)
            if relation is not None:
                add(union, relation, relation << (n*j))
        local.append(len(reduced))
    check(len(set(local)) == 1)
    # The coefficient vector of the constant function is bit 0.
    answer = add(union.copy(), 1)
    print('features', len(functions), 'degree', degree, 'indices', len(target),
          'basis', n, 'restricted', local[0], 'sum of kernels', len(union),
          'contains 1', answer is not None)
    if answer is None:
        if save_dual:
            path, tables = save_dual
            # Find a functional on the column basis with value 1 on the
            # constant and 0 on all the kernels, via triangular substitution.
            check(0 not in union)
            z = 1
            for k, (row, _) in sorted(union.items()):
                if (row & z).bit_count() & 1:
                    z |= 1 << k
            check(all((row & z).bit_count() % 2 == 0 for row, _ in union.values()))
            dual = {}
            rows = {}
            for i in target:
                piv = {}
                indices = []
                for t, (g, h, exposed) in enumerate(tables):
                    if (exposed >> i) & 1:
                        if t not in rows:
                            rows[t] = sum((v >> t & 1) << q for q, v in enumerate(basis))
                        add(piv, rows[t], 1 << len(indices))
                        indices.append(g | h << 16)
                        if len(piv) == local[0]:
                            break
                x = add(piv.copy(), z)
                check(x is not None and x.bit_count() & 1)
                dual[str(i)] = [v for j, v in enumerate(indices) if x >> j & 1]
            with open(path, 'w', encoding='utf-8') as f:
                json.dump(dual, f, separators=(',', ':'))
                f.write('\n')
            print('Dual lists', [len(lst) for lst in dual.values()])
        return None
    return {str(i): [[NAMES[k] for k in mon]
                     for q, mon in enumerate(mons) if (answer >> (n*j + q)) & 1]
            for j, i in enumerate(target)}


def verify(polys, full, functions, masks):
    check(set(polys) == {str(i) for i in TARGETS})
    entries = dict(zip(NAMES, functions))
    acc = 0
    for i, terms in polys.items():
        p = 0
        for term in terms:
            check(len(set(term)) == len(term) <= 3)
            v = full
            for variable in term:
                v &= entries[variable]
            p ^= v
        check((p & masks[int(i)]) == 0)
        acc ^= p
    check(acc == full)
    print('Verified the four cubics. Monomial counts', [len(polys[str(i)]) for i in TARGETS])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--write')
    group.add_argument('--check')
    parser.add_argument('--dual', help='also generate a degree-two dual certificate during search')
    args = parser.parse_args()
    tables = pairs()
    full, functions, masks = transpose(tables)
    if args.check:
        with open(args.check, encoding='utf-8') as f:
            verify(json.load(f), full, functions, masks)
        return
    check(partition(full, functions, masks, 2, POINTS) is None)
    moments = functions + [functions[i] & functions[16+i] for i in POINTS]
    dual = (args.dual, tables) if args.dual else None
    check(partition(full, moments, masks, 2, POINTS, dual) is None)
    polys = partition(full, functions, masks, 3, TARGETS)
    check(polys is not None)
    verify(polys, full, functions, masks)
    if args.write:
        with open(args.write, 'w', encoding='utf-8') as f:
            json.dump(polys, f, separators=(',', ':'))
            f.write('\n')


if __name__ == '__main__':
    main()
