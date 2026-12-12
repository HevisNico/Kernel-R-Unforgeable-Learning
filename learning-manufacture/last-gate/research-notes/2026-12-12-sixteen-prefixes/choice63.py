"""Two sufficient tests for the four-bit choice problem in Kernel R #63.

Python 3.10+ and the standard library only. Prefix variables are 1..4,
least significant first. Neither test assumes satisfiability. Reported
candidates form an outer bound except when projection is complete.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd
import argparse
import heapq
import json

PREFIX = frozenset(range(1, 5))
ALL = list(range(16))


class Abstain(Exception):
    """The input is outside a recognized sufficient case."""


def need(test):
    if not test:
        raise Abstain


def bit(s, k):
    return s >> (k - 1) & 1


def rank(cols):
    pivots = {}
    for c in cols:
        while c:
            k = c.bit_length()
            if k not in pivots:
                pivots[k] = c
                break
            c ^= pivots[k]
    return len(pivots)


def answer(candidates, method, **info):
    cs = sorted(candidates)
    out = dict(method=method, candidates=cs,
               delete_one=next((i for i in ALL if i not in cs), None), **info)
    if len(cs) == 1:
        i = cs[0]
        u = [sum(bit(s, k) << s for s in ALL) for k in range(1, 5)]
        t = [x if bit(i, k) else x ^ 65535 for k, x in enumerate(u, 1)]
        g, h = t[0] & t[1], t[0] & t[1] & u[2]
        cols = [a & b for a, b in combinations_with_replacement([65535, *u, g, h], 2)]
        dep = 65535 ^ t[0]
        r = rank(cols)
        exposed = [s for s in ALL if rank(cols + [1 << s]) == r]
        if r != 14 or i not in exposed or any((dep & c).bit_count() & 1 for c in cols):
            raise ArithmeticError("trace check failed")
        out["trace"] = dict(rank=r, exposed=exposed, dependence=dep, gates=[g, h])
    return out


@lru_cache(maxsize=256)
def classify(mask):
    """Classify a scope allowing arbitrary independent literal flips."""
    allowed = [x for x in range(8) if mask >> x & 1]
    if len(allowed) == 3:
        # The carry table is one-hot up to literal flips.
        center = sum((sum(x >> k & 1 for x in allowed) >= 2) << k for k in range(3))
        if {center ^ x for x in allowed} == {1, 2, 4}:
            return 'merge', center
    if len(allowed) == 4:
        for a, b in combinations(range(3), 2):
            par = {(x >> a ^ x >> b) & 1 for x in allowed}
            if len(par) == 1:
                return 'equal', (a, b, par.pop())
        par = {x.bit_count() & 1 for x in allowed}
        if len(par) == 1:
            return 'xor', par.pop()
        for k in range(3):
            count = sum(x >> k & 1 for x in allowed)
            if count not in (1, 3):
                continue
            rare = next(x for x in allowed if (x >> k & 1) == int(count == 1))
            flips = rare ^ 7
            inputs = 7 ^ (1 << k)
            if all(((x ^ flips) >> k & 1) == int((x ^ flips) & inputs == inputs)
                   for x in allowed):
                return 'and', (k, flips)
    raise Abstain


def equation(terms, const=0):
    """Sum of c times (variable XOR flip), plus const, is zero over Z."""
    row = {}
    for v, c, flip in terms:
        need(v > 0 and v not in row)
        row[v] = -c if flip else c
        if flip:
            const += c
    if const:
        row[0] = const
    return row


def parse(clauses):
    groups, rows = {}, []
    fixed, eq_count, merged, outputs, used = set(), Counter(), set(), set(), Counter()
    for c in clauses:
        need(all(c) and len(c) in (1, 3))
        ids = tuple(sorted(map(abs, c)))
        if len(ids) == 1:
            rows.append({ids[0]: 1, 0: -int(c[0] > 0)})
            fixed.add(ids[0])
            continue
        need(ids[0] < ids[1] < ids[2])
        bad = sum(((-v in c) << k) for k, v in enumerate(ids))
        groups[ids] = groups.get(ids, 255) & ~(1 << bad)
    gates, xors, flips = [], {}, {}
    for ids, mask in groups.items():
        kind, data = classify(mask)
        if kind == 'and':
            k, changes = data
            a, b = [v for j, v in enumerate(ids) if j != k]
            gates.append((a, b, ids[k]))
            for j, v in enumerate(ids):
                sign = changes >> j & 1
                need(flips.setdefault(v, sign) == sign)
            used.update([a, b])
            outputs.add(ids[k])
        elif kind == 'xor':
            for j, v in enumerate(ids):
                key = ids[:j] + ids[j+1:]
                need(key not in xors)
                xors[key] = v, data
        elif kind == 'equal':
            a, b, par = data
            eq_count.update([ids[a], ids[b]])
            rows.append(equation([(ids[a], 1, 0), (ids[b], -1, par)]))
        else:
            merged.update(ids)
            rows.append(equation([(v, 1, data >> j & 1) for j, v in enumerate(ids)], -1))
    need(gates and len(xors) == 3 * len(gates))
    for a, b, c in gates:
        need((a, b) in xors)
        s, par = xors[a, b]
        outputs.add(s)
        rows.append(equation([(a, 1, flips[a]), (b, 1, flips[b]),
                              (s, -1, par ^ flips[a] ^ flips[b]), (c, -2, flips[c])]))
    ports = set(used) - fixed - outputs - merged - set(eq_count) - PREFIX
    need(ports and all(used[v] == 2 for v in ports))
    quotient = {v for v, n in eq_count.items() if n >= 2} - PREFIX
    return rows, ports, quotient, flips


def components(adj):
    unseen = set(range(len(adj)))
    while unseen:
        root = unseen.pop()
        block, stack = [root], [root]
        while stack:
            for v in adj[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    stack.append(v)
                    block.append(v)
        yield block


def local_rows(rows, ports, quotient):
    occ = defaultdict(list)
    for i, row in enumerate(rows):
        for v in row:
            if v:
                occ[v].append(i)
    adj = [dict() for row in rows]
    terminals = PREFIX | ports | quotient
    for v, seen in occ.items():
        if v in terminals:
            continue
        need(len(seen) == 2)
        i, j = seen
        adj[i][j] = v
        adj[j][i] = v
    result = []
    for block in components(adj):
        weights = {block[0]: Fraction(1)}
        for i in block:
            for j, v in adj[i].items():
                if j not in weights:
                    weights[j] = -weights[i] * rows[i][v] / rows[j][v]
        total = defaultdict(Fraction)
        for i in block:
            for v, c in rows[i].items():
                total[v] += c * weights[i]
        total = {v: t for v, t in total.items() if t}
        need(set(total) <= terminals | {0})
        result.append(total)
    return result


def two_layers(blocks, ports):
    ends = defaultdict(list)
    for i, row in enumerate(blocks):
        for v in row:
            if v in ports:
                ends[v].append(i)
    need(set(ends) == ports and all(len(pair) == 2 for pair in ends.values()))
    bundles = defaultdict(list)
    for v, pair in ends.items():
        bundles[tuple(pair)].append(v)
    adj = [set() for _ in blocks]
    x = {}
    for (i, j), wires in bundles.items():
        if len(wires) == 1:
            need(i not in x and j not in x)
            x[i] = x[j] = wires[0]
        else:
            adj[i].add(j)
            adj[j].add(i)
    parts = list(components(adj))
    common = set(x.values())
    need(len(parts) == 2 and len(x) == len(blocks) and common)
    need(all(len(part) == len(common) and {x[i] for i in part} == common for part in parts))
    return parts, x


def sum_layer(blocks, part, x, flips):
    aggregate = Counter()
    common = {x[i] for i in part}
    for i in part:
        row = blocks[i]
        scale = (1 - 2*flips[x[i]]) / row[x[i]]
        for v, t in row.items():
            value = t * scale
            need(value.denominator == 1)
            aggregate[v] += int(value)
    for v in common:
        need(aggregate[v] == 1 - 2*flips[v])
        aggregate[0] -= flips[v]
    modulus = 0
    for v, c in aggregate.items():
        if v and v not in PREFIX and v not in common:
            modulus = gcd(modulus, c)
    need(modulus > 1)
    return dict(modulus=modulus, constant=aggregate[0] % modulus,
                coefficients=[aggregate[k] for k in range(1, 5)])


def counters(clauses):
    """On failure give no information. At no point do we test a live mask."""
    try:
        rows, ports, quotient, flips = parse(clauses)
        blocks = local_rows(rows, ports, quotient)
        parts, x = two_layers(blocks, ports)
        layers = [sum_layer(blocks, part, x, flips) for part in parts]
        layers.sort(key=lambda t: (t['modulus'], t['coefficients']))
        m = len(set(x.values()))
        def valid(layer, s, weight):
            y = layer['constant'] + weight
            y += sum(bit(s, k)*c for k, c in enumerate(layer['coefficients'], 1))
            return y % layer['modulus'] == 0
        weights = {}
        for s in ALL:
            allowed = [w for w in range(m + 1) if all(valid(layer, s, w) for layer in layers)]
            if allowed:
                weights[s] = allowed
        return answer(weights, "counters", shared=m, layers=layers, weights=weights)
    except Abstain:
        return answer(ALL, "unrecognized")


@lru_cache(maxsize=256)
def polarity_masks(d):
    return [sum(1 << x for x in range(1 << d) if (x >> j & 1) == t)
            for j in range(d) for t in (0, 1)]


def resolve(pos, neg, nb):
    if not pos or not neg:
        return
    if len(nb) > 12 or len(pos)*len(neg) <= 1 << len(nb):
        for a in pos:
            for b in neg:
                yield a | b
        return
    # Bit-parallel truth-table projection. Each bit labels one assignment.
    variables = sorted(nb)
    masks = polarity_masks(len(nb))
    fails = {v: masks[2*j] for j, v in enumerate(variables)}
    fails.update({-v: masks[2*j+1] for j, v in enumerate(variables)})
    full = (1 << (1 << len(nb))) - 1
    bad = full
    for side in (pos, neg):
        some = 0
        for c in side:
            m = full
            for t in c:
                m &= fails[t]
            some |= m
        bad &= some
    while bad:
        s = (bad & -bad).bit_length() - 1
        yield frozenset(-v if (s >> j & 1) else v for j, v in enumerate(variables))
        bad &= bad - 1


def project(clauses, width=8):
    """Eliminate only variables of current primal degree <= width."""
    if width < 0:
        raise ValueError('negative width')
    db, occ = set(), defaultdict(set)
    heap, deleted = [], 0

    def add(c):
        if not c.isdisjoint(-x for x in c) or c in db:
            return
        db.add(c)
        for t in c:
            occ[abs(t)].add(c)

    def neighbors(v):
        return {abs(t) for c in occ[v] for t in c if abs(t) != v}

    def schedule(v):
        if v not in PREFIX and occ[v]:
            d = len(neighbors(v))
            if d <= width:
                heapq.heappush(heap, (d, v))

    for raw in clauses:
        if 0 in raw:
            raise ValueError('zero literal')
        add(frozenset(raw))
    for v in list(occ):
        schedule(v)
    peak = 0
    while heap and frozenset() not in db:
        d, v = heapq.heappop(heap)
        if not occ[v]:
            continue
        nb = neighbors(v)
        if len(nb) != d:
            continue
        peak = max(peak, d)
        pos, neg = [], []
        for c in list(occ[v]):
            db.remove(c)
            for t in c:
                occ[abs(t)].remove(c)
            if v in c:
                pos.append(c - {v})
            else:
                neg.append(c - {-v})
        for c in resolve(pos, neg, nb):
            add(c)
        deleted += 1
        for u in nb:
            schedule(u)
    tiny = [c for c in db if all(abs(t) in PREFIX for t in c)]
    cs = [s for s in ALL if all(any(bit(s, abs(t)) == (t > 0) for t in c) for c in tiny)]
    return answer(cs, "projection", eliminated=deleted, max_degree=peak,
                  exact=(len(tiny) == len(db) or not cs), residual=len(db))


def dimacs(path):
    clauses, cur = [], []
    with open(path, encoding="utf-8") as f:
        for line in f:
            if not line.strip() or line.lstrip().startswith(('c', 'p', '%')):
                continue
            for t in map(int, line.split()):
                if t:
                    cur.append(t)
                else:
                    clauses.append(tuple(cur))
                    cur = []
    if cur:
        raise ValueError('unterminated DIMACS clause')
    return clauses


def solve(clauses, width=8):
    test = counters(clauses)
    if len(test['candidates']) < 16:
        return test
    return project(clauses, width)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('filename')
    parser.add_argument('--width', type=int, default=8)
    args = parser.parse_args()
    print(json.dumps(solve(dimacs(args.filename), args.width), indent=2))
