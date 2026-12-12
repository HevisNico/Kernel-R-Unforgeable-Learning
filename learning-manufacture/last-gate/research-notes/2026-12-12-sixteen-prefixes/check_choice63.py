"""Finite positive checks and a certified failure for the two tests.

No third-party packages. The original PR module is used only to generate
fixtures and to make a direct comparison. The solver never imports it.
"""
import argparse
from collections import Counter
import itertools
from pathlib import Path
from random import Random

import choice63 as c
import kernel_r_public_choice as pr


def check(ok):
    if not ok:
        raise ArithmeticError('regression failed')


def scramble(cs, seed):
    rng = Random(seed)
    ids = sorted({abs(l) for clause in cs for l in clause} - c.PREFIX)
    perm = [x*rng.choice((-1, 1)) for x in ids]
    rng.shuffle(perm)
    mapping = {k: k for k in c.PREFIX} | dict(zip(ids, perm))
    mixed = [tuple(rng.sample([mapping[abs(l)]*(1 if l > 0 else -1) for l in cl], len(cl)))
             for cl in cs]
    rng.shuffle(mixed)
    return mixed


def local():
    counts = Counter()
    for mask in range(256):
        try:
            kind, data = c.classify(mask)
        except c.Abstain:
            continue
        counts[kind] += 1
        for x in range(8):
            b = [(x >> i) & 1 for i in range(3)]
            if kind == 'and':
                k, flips = data
                y = [s ^ (flips >> i & 1) for i, s in enumerate(b)]
                truth = y[k] == y[(k+1)%3] * y[(k+2)%3]
            elif kind == 'xor':
                truth = sum(b) % 2 == data
            elif kind == 'equal':
                a, d, par = data
                truth = b[a] ^ b[d] == par
            else:
                truth = (x ^ data).bit_count() == 1
            check(truth == bool(mask >> x & 1))
    check(counts == {'and': 24, 'xor': 2, 'merge': 8, 'equal': 6})
    print('All 256 ternary relations checked', sorted(counts.items()))


def brute(cs):
    n = max([4] + [abs(t) for clause in cs for t in clause])
    return sorted({x & 15 for x in range(1 << n) if all(
        any(c.bit(x, abs(t)) == (t > 0) for t in clause) for clause in cs)})


def random_projection():
    rng = Random(63)
    for i in range(300):
        n = rng.randint(4, 9)
        cs = [tuple(rng.choice((-1, 1))*v for v in rng.sample(range(1, n+1), rng.randint(1, 3)))
              for _ in range(rng.randint(0, 40))]
        live = brute(cs)
        ans = c.project(cs, 8)
        check(ans['exact'] and ans['candidates'] == live)
        check(set(live) <= set(c.solve(cs, rng.randint(0, 3))['candidates']))
    check(c.solve([])['candidates'] == c.ALL and c.solve([()])['candidates'] == [])
    print('Projection compared with exhaustive search on 300 small CNFs')


def masks(extra):
    base = [(k, 5*a, 6*b) for k, a, b in itertools.product(range(1, 5), (-1, 1), (-1, 1))]
    guarded = pr.wrap(base)
    check(brute(base) == [15] and len(guarded) == 5272)
    check(pr.from_cnf(guarded, 43)['candidates'] == c.ALL and not pr.probe_guards(guarded))
    for cs in [pr.weak_instance(), pr.mask_formula(base, 3)[0],
               pr.mask_formula(base, 7)[0], pr.mask_formula(base, 150)[0],
               guarded, pr.wrap(pr.weak_instance())]:
        ans = c.solve(cs)
        check(ans['exact'] and ans['candidates'] == [15] and ans['trace']['rank'] == 14)
        print('Projection', len(cs), 'clauses', 'max degree', ans['max_degree'],
              'eliminated', ans['eliminated'], 'exact candidates', ans['candidates'])
    for seed in range(extra):
        ans = c.solve(scramble(guarded, seed))
        check(ans['exact'] and ans['candidates'] == [15])
    print('Repeated 5272-clause test with signed permutations', extra)


def flows():
    cases = [(16, 37, 41, 1, 11, 'cycle'), (16, 37, 41, 0, 0, 'cube'),
             (16, 37, 41, 1, 15, 'cube'), (16, 36, 42, 1, 7, 'cube'),
             (20, 45, 54, 4, 10, 'star'), (17, 39, 50, 2, 5, 'path'),
             (64, 83, 89, 22, 9, 'cube')]
    for n, p, q, b, j, graph in cases:
        edges = None
        if graph == 'cube':
            edges = [(v, v ^ (1 << t)) for v in range(n) for t in range(n.bit_length()-1)
                     if not (v >> t) & 1]
        elif graph == 'star':
            edges = [(0, v) for v in range(1, n)]
        elif graph == 'path':
            edges = [(v, v+1) for v in range(n-1)]
        cs = pr.paired_cnf(n, p, q, b, j, seed=2 if edges is None else 835+j, edges=edges)
        variables = max(abs(v) for cl in cs for v in cl)
        test = c.solve(scramble(cs, 45))
        check(test['method'] == 'counters' and test['shared'] == n)
        check(test['candidates'] == [j] and test['trace']['rank'] == 14)
        check(test['weights'] == {j: [b+j]})
        check(test['layers'] == [
            dict(modulus=p, constant=(-(b+j)) % p, coefficients=[0]*4),
            dict(modulus=q, constant=(-b) % q, coefficients=[-1, -2, -4, -8])])
        print(graph, n, 'variables', variables, 'clauses', len(cs),
              'moduli', [t['modulus'] for t in test['layers']], 'candidates', test['candidates'])
        if n == 64:
            check(len(cs) == 290136 and variables == 80855)
            print('Largest signed instance', test)


def projective(seed=116):
    ids = [1, 2, 4, 8]
    ids.extend(v for v in range(1, 32) if v not in ids)
    inv = {v: i+1 for i, v in enumerate(ids)}
    rng, out = Random(seed), []
    for a in range(1, 32):
        for b in range(a+1, 32):
            if (a ^ b) <= b:
                continue
            mask = rng.randrange(1, 8)
            out.append(tuple(inv[v] if mask >> i & 1 else -inv[v]
                             for i, v in enumerate((a, b, a ^ b))))
    return out


def prove_unique(cs):
    """Exhaustive split with unit propagation. No solver under test is called."""
    counts = Counter()

    def visit(clauses, assigned):
        counts['nodes'] += 1
        while clauses:
            small = min(clauses, key=len)
            if not small:
                counts['conflicts'] += 1
                return
            if len(small) > 1:
                v = abs(small[0])
                for t in (v, -v):
                    visit(clauses + [(t,)], assigned)
                return
            t = small[0]
            assigned = assigned | {t}
            clauses = [tuple(x for x in cl if x != -t) if -t in cl else cl
                       for cl in clauses if t not in cl]
        counts['accept'] += 1
        check(assigned == set(range(1, 32)))

    visit(cs, set())
    check(counts == dict(nodes=131, conflicts=65, accept=1))
    return counts


def obstruction():
    cs = c.dimacs(Path(__file__).with_name('projective31.cnf'))
    check(cs == projective() and len(cs) == 155)
    counts = Counter(t for cl in cs for t in cl)
    check(all(counts[s*v] >= 2 for s in (-1, 1) for v in range(1, 32)))
    pair_count = Counter(pair for cl in cs for pair in itertools.combinations(sorted(map(abs, cl)), 2))
    check(len(pair_count) == 465 and set(pair_count.values()) == {1})
    check(not pr.affine_from_cnf(cs) and not pr.probe_guards(cs))
    check(len(pr.simplify_with_forces(cs, set())) == len(cs))
    ans = c.solve(cs)
    check(ans['candidates'] == c.ALL and not ans['exact'] and ans['eliminated'] == 0)
    print('Projective obstruction', dict(prove_unique(cs)), 'unique live 15, retained', len(ans['candidates']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stress', action='store_true', help='test all 50 hidden signed permutations')
    args = parser.parse_args()
    local()
    random_projection()
    masks(50 if args.stress else 1)
    flows()
    obstruction()
