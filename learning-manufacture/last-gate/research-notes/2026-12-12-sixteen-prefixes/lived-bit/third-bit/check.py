"""Check the third-bit construction using the neighboring rewrite model."""
import argparse
import importlib.util
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random

import bands
import ranks

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'honest-rewrite'))
import network

REFERENCE = None
TRANSITIONS = 0


def step(cells, start, lesson):
    global TRANSITIONS
    TRANSITIONS += 1
    result = network.step(cells, start, lesson, 2)
    if REFERENCE is not None:
        assert result == REFERENCE(cells, start, lesson, 2)
    return result[0]


def subsets(lines):
    return list(network.subsets(sorted(lines)))


def raw(label):
    return ('x', label)


def append(cells, *ports):
    assert 1 <= len(ports) <= 3
    cells.append((list(ports), 1))
    return ('c', len(cells)-1)


def guard(cells):
    return append(cells, *map(raw, 'abc'))


def train(cells, data, extra=()):
    depth, size = [], 0
    for ports, th in cells:
        assert th == 1
        depth.append(1+max([depth[v] for k, v in ports if k == 'c'] or [0]))
        size += len(ports)
    assert max(depth) <= 4
    a, b = frozenset('abc'), frozenset('a')
    w, u, v = [frozenset(data) | {k} for k in 'abc']
    w = w | set(extra)
    h, k = [a, b, w, u, v], [b, a, w, u, v]
    assert len(set(h)) == 5

    def endpoint(history):
        s = (0,)*size
        for lesson in history:
            s = step(cells, s, lesson)
        assert max(s) == 1
        assert all(step(cells, s, lesson) == s for lesson in history)
        return s

    x, y = endpoint(h), endpoint(k)
    assert x != y and all(i <= j for i, j in zip(x, y))
    return h, k, x, y


def one_read(cells, start, target, available, required=(), forbidden=()):
    """AND/OR pruning. Only available varies. Return None on failure."""
    assert max(start) < 2
    if any(v-u not in (0, 1) for u, v in zip(start, target)):
        return None
    cones, check, need, drop, offset = [], [], [], set(forbidden), 0
    for ports, theta in cells:
        sources = [{v} if typ == 'x' else cones[v] for typ, v in ports]
        delta = [i for i in range(len(ports)) if start[offset+i] != target[offset+i]]
        if delta:
            if sum(start[offset+i] for i in delta) >= theta:
                return None
            cones.append(set())
            for i, sources_i in enumerate(sources):
                if i in delta:
                    need.append(sources_i)
                else:
                    drop.update(sources_i)
        else:
            cones.append(set().union(*sources))
            check.append((sources, theta, offset))
        offset += len(ports)
    live = set(available)-drop
    for _ in range(len(available)):
        allowed = live.copy()
        for sources, theta, offset in check:
            weight = sum(start[offset+i] for i, c in enumerate(sources) if live & c)
            if weight < theta:
                allowed.difference_update(*sources)
        if allowed == live:
            break
        live = allowed
    if set(required) <= live and all(live & c for c in need):
        return frozenset(live)
    return None


def check_one():
    rng = Random(5461)
    lines = tuple('abcd')
    cases = 0
    for _ in range(120):
        cells = []
        for i in range(rng.randint(1, 7)):
            choices = list(map(raw, lines))+[('c', j) for j in range(i)]
            cells.append((rng.sample(choices, rng.randint(1, 3)), rng.randint(1, 3)))
        start = tuple(rng.randrange(2) for _ in range(sum(len(p) for p, _ in cells)))
        images = {s: step(cells, start, s) for s in subsets(lines)}
        targets = set(images.values()) | {tuple(u+rng.randrange(2) for u in start)}
        for goal in targets:
            for a in subsets(lines):
                assert network.largest_step(cells, start, goal, a) == one_read(cells, start, goal, a)
                for pin in [None, *product([0, 1], repeat=3)]:
                    yes = set() if pin is None else {v for v, b in zip(lines, pin) if b}
                    no = set() if pin is None else set(lines[:3])-yes
                    actual = [s for s, y in images.items() if y == goal and yes <= s <= a and not no & s]
                    got = one_read(cells, start, goal, a, yes, no)
                    if actual:
                        assert got in actual and all(s <= got for s in actual)
                    else:
                        assert got is None
                    cases += 1
    print('One read, brute-force comparisons including fixed pins:', cases)


def check_converse():
    tested = 0
    for gates in product(*[[(op, u, v) for op in ('or', 'and')
                             for u, v in combinations(range(i), 2)] for i in range(3, 6)]):
        cells = []
        g = guard(cells)
        for i, (op, u, v) in enumerate(gates, 3):
            sig = append(cells, raw(i))
            for children in ([(u,), (v,)] if op == 'and' else [(u, v)]):
                append(cells, sig, *map(raw, children))
        out1 = append(cells, raw(5))
        out2 = append(cells, out1)
        append(cells, out2, g)
        _, _, x, y = train(cells, range(6))
        images = {s for s in subsets(range(6)) if step(cells, x, s) == y}
        for mask in subsets(range(3)):
            values = [i in mask for i in range(3)]
            for op, u, v in gates:
                values.append((all if op == 'and' else any)((values[u], values[v])))
            a = mask | {3, 4, 5}
            assert values[-1] == any(s <= a for s in images)
            assert values[-1] == (one_read(cells, x, y, a) is not None)
            tested += 1
    print('Monotone circuits compiled into one read, circuit/mask pairs:', tested)


def neg(lit):
    if lit in ('T', 'F'):
        return 'F' if lit == 'T' else 'T'
    return str(-int(lit))


class Formula:
    def __init__(self, n):
        self.n = n
        self.primary = n
        self.edges = set()
        self.gates = []

    def split(self, *lits):
        self.edges.add(frozenset(lits))

    def implies(self, x, y):
        self.split('F', neg(x), y)

    def nor(self, x, y):
        self.n += 1
        z = str(self.n)
        self.gates.append((x, y, z))
        self.split(x, y, z)
        self.implies(z, neg(x))
        self.implies(z, neg(y))
        return z

    def conj(self, x, y):
        return self.nor(neg(x), neg(y))

    def disj(self, x, y):
        return neg(self.nor(x, y))

    def xor(self, x, y):
        return self.disj(self.conj(x, neg(y)), self.conj(neg(x), y))

    def fold(self, fn, lits, default):
        it = iter(lits)
        val = next(it, default)
        for lit in it:
            val = fn(val, lit)
        return val

    def extension(self, values):
        assert len(values) == self.primary
        pos = {'T', *(str(i if val else -i) for i, val in enumerate(values, 1))}
        for x, y, z in self.gates:
            pos.add(z if not (x in pos or y in pos) else neg(z))
        return pos


def check_nor():
    count = 0
    for x, y in product(['T', 'F', '1', '-1', '2', '-2'], repeat=2):
        f = Formula(2)
        f.nor(x, y)
        for a, b, z in product([0, 1], repeat=3):
            pos = {'T', '1' if a else '-1', '2' if b else '-2', '3' if z else '-3'}
            ok = all(pos & s and s-pos for s in f.edges)
            assert ok == (z == (x not in pos and y not in pos))
            count += 1
    print('Signed NOR cases including repeated literals and constants:', count)


def build(f, requests):
    """Attach the request tests to the standard five-lesson network."""
    cells, data, hx0, hy0, x0, y0, bits = network.build(f.n, f.edges)
    base_len = len(x0)
    extra = tuple('e'+str(i) for i in range(len(requests)))
    for r, e in zip(requests, extra):
        rr, re = append(cells, raw(r)), append(cells, raw(e))
        append(cells, rr, raw('F'), raw(e))
        append(cells, re, raw(r))
        append(cells, re, raw('T'))
    hx, hy, x, y = train(cells, data, extra)
    assert (x[:base_len], y[:base_len]) == (x0, y0)
    assert [s-set(extra) for s in hx] == hx0
    assert [s-set(extra) for s in hy] == hy0
    assert x[base_len:] == y[base_len:] == (1, 1, 0, 1, 1, 0, 1, 0, 1)*len(extra)
    return cells, set(data), extra, x, y, bits


def check_permission():
    cells, data, extra, x, y, _ = build(Formula(1), ('1',))
    count = 0
    for permitted in subsets(extra):
        lines = subsets(data | permitted)
        hits = []
        for u in lines:
            mid = step(cells, x, u)
            for v in lines:
                if step(cells, mid, v) == y:
                    hits.append((u, v))
                count += 1
        expected = [({'T', '-1'}, {'F', '1'})]
        if permitted:
            expected.append(({'T', '1', 'e0'}, {'F', '-1'}))
        assert len(hits) == 2*len(expected)
        assert all((u, v) in hits and (v, u) in hits for u, v in expected)
    print('Single request, all ordered pairs of arbitrary reads across both masks:', count)


def cover(f, req, assignments):
    cells, data, extra, x, y, bits = build(f, req)
    paths = []
    for pos in assignments:
        assert 'T' in pos and 'F' not in pos
        used = frozenset(i for i, r in enumerate(req) if r in pos)
        one, two = pos | {extra[i] for i in used}, data-pos
        ok = all(pos & s and s-pos for s in f.edges)
        for a, b in [(one, two), (two, one)]:
            mid = step(cells, x, a)
            end = step(cells, mid, b)
            assert (end == y) == ok
            if ok:
                answers = tuple(int(mid[bits[str(i)]] == mid[bits['T']]) for i in range(1, 4))
                assert answers == tuple(int(str(i) in pos) for i in range(1, 4))
                paths.append((used, answers))
    return cells, paths


def check_parity():
    f = Formula(3)
    parity = f.xor(f.xor('1', '2'), '3')
    assignments = [{str(i if v else -i) for i, v in enumerate(values, 1)} | {'T'}
                   for values in product([0, 1], repeat=f.n)]
    _, paths = cover(f, [parity], assignments)
    assert len(paths) == 16
    for used, ans in paths:
        assert bool(used) == bool(sum(ans) % 2)
    print('Parity, all signed assignments including incorrect internal gates, both orders:',
          2*len(assignments))


def check_paired_sat():
    # Two signed unit clauses on one variable, coded by two pairs of permissions.
    # A true formula requires both signs to agree with the chosen assignment.
    f = Formula(8)
    parity = f.xor(f.xor('1', '2'), '3')
    req = ['4', '5', '6', '7']
    w = '8'
    for v in req+[w]:
        f.implies(v, parity)
    tests = [f.xor(req[0], req[1]), f.xor(req[2], req[3]),
             neg(f.xor(req[1], w)), neg(f.xor(req[3], w))]
    f.implies(parity, f.fold(f.conj, tests, 'T'))
    _, paths = cover(f, req, (f.extension(v) for v in product([0, 1], repeat=8)))
    for mask in subsets(range(4)):
        m = sum(s in mask and 2+s in mask for s in (0, 1))
        out = Counter(ans for used, ans in paths if used <= mask)
        assert sum(out.values()) == 8*(1+m)
        assert all(out[a] == (2*m if sum(a) % 2 else 2) for a in product([0, 1], repeat=3))
        assert sum(v for a, v in out.items() if sum(a) % 2) == 8*m
    for u, v in product([0, 1], repeat=2):
        mask = {u, 2+v}
        assert (u == v) == any(sum(a) % 2 and used <= mask for used, a in paths)
    print('Paired SAT, all 16 masks including four equal-weight formula encodings: PASS')


def polynomial_case(p, t):
    # A finite truth table is used for these tiny test fixtures only.
    coeffs = list(product(range(p), repeat=t))
    width = (len(coeffs)-1).bit_length()
    f = Formula(3+width)
    parity = f.xor(f.xor('1', '2'), '3')
    w = [str(4+j) for j in range(width)]
    for bit in w:
        f.implies(bit, parity)
    terms = [f.fold(f.conj, [v if i >> j & 1 else neg(v) for j, v in enumerate(w)], 'T')
             for i in range(len(coeffs))]
    f.implies(parity, f.fold(f.disj, terms, 'F'))

    def horner(c, x):
        v = 0
        for a in reversed(c):
            v = (v*x+a) % p
        return v

    req = [f.conj(parity, f.fold(f.disj, [term for term, c in zip(terms, coeffs)
                                           if horner(c, x) == y], 'F'))
           for x in range(p) for y in range(p)]
    values = product([0, 1], repeat=f.primary)
    cells, paths = cover(f, req, (f.extension(v) for v in values))
    # Independent reference, direct powers instead of Horner evaluation.
    graphs = [frozenset(x*p + sum(a*x**i for i, a in enumerate(c)) % p for x in range(p))
              for c in coeffs]
    assert len(set(graphs)) == len(graphs)
    need = 0
    masks = subsets(range(p*p))
    for mask in masks:
        m = sum(s <= mask for s in graphs)
        out = Counter(ans for used, ans in paths if used <= mask)
        assert len(out) == 4+4*int(m > 0)
        for a in product([0, 1], repeat=3):
            assert out[a] == (2*m if sum(a) % 2 else 2)
        for i, j in combinations(range(3), 2):
            pairs = Counter()
            for a, n in out.items():
                pairs[(a[i], a[j])] += n
            assert len(pairs) == 4 and set(pairs.values()) == {2*(1+m)}
        need += len(out) > 4
    print(f'p={p}, t={t}: {len(cells)} cells, {len(masks)} masks, {need} need 3 bits, '
          f'{len(masks)-need} need 2 bits, all pair marginals uniform')


def main():
    global REFERENCE
    if not __debug__:
        raise RuntimeError('Assertions required')
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--reference', type=Path, help='Trusted kernel-R closure.py')
    opt = arg.parse_args()
    if opt.reference:
        spec = importlib.util.spec_from_file_location('reference_closure', opt.reference)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        REFERENCE = module.step
    check_one()
    check_converse()
    check_nor()
    check_permission()
    check_parity()
    check_paired_sat()
    for p, t in [(2, 1), (2, 2), (3, 1), (3, 2)]:
        polynomial_case(p, t)
    print('Transitions:', TRANSITIONS, 'checked against closure.py:', REFERENCE is not None)
    ranks.main()
    bands.main()
    print('PASS')


if __name__ == '__main__':
    main()
