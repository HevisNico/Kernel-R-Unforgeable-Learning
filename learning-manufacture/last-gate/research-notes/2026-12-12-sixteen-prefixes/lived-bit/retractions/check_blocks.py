"""Boolean block controls for the compiler in ../residual.

Only the original, forward tuple order is promised in the positive decoding
test. Reversing the table is a negative control. The RUP certificate is
checked directly on ports by the existing opening-reader checker.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from itertools import product
from random import Random
from types import SimpleNamespace
import sys

from model import LIVED_BIT, wire_gates
from boolean_blocks import add_block, compile_boolean, example as fixture_clauses
from tables import Tables

sys.path.insert(0, str(LIVED_BIT / 'opening-reader'))
from three_pins import check_steps

BITS = tuple(product((0, 1), repeat=3))


class Builder:
    """Independent emitter. Only the test harness sees these semantic labels."""
    def __init__(self):
        self.one = ("one",)
        self.values = {}
        self.relations = []
        self.gates = []

    def domain(self, key):
        u, v = (("bit", key, b) for b in (0, 1))
        self.values[key] = (u, v)
        self.gates.append((u, v, self.one))

    def relation(self, keys, words):
        j = len(self.relations)
        terms = {w: ("tuple", j, w) for w in words}
        self.relations.append((keys, terms))
        for i, key in enumerate(keys):
            for bit in (0, 1):
                subset = [s for w, s in terms.items() if w[i] == bit]
                assert len(subset) >= 2
                first = subset[0]
                for k, s in enumerate(subset[1:], 2):
                    dest = self.values[key][bit] if k == len(subset) else ("add", len(self.gates))
                    self.gates.append((first, s, dest))
                    first = dest

    def clause(self, keys, c, reverse=False):
        assert len(set(keys)) == 3
        forbidden = tuple(int(l < 0) for l in c)
        self.relation(keys, [w for w in (BITS[::-1] if reverse else BITS) if w != forbidden])

    def block(self, keys, clauses, reverse=False):
        for key in keys:
            self.domain(key)
        for c in clauses:
            self.clause(tuple(keys[abs(l)-1] for l in c), c, reverse)

    def emit(self):
        names = {self.one} | {v for gate in self.gates for v in gate}
        table = SimpleNamespace(one=self.one, gates=self.gates, count=len(names))
        rec, labels, owners = wire_gates(table)
        self.owners = len(owners)
        self.tags = [None] + [owners[s] for s in rec.writers[:-1]] + list(labels.values())
        self.order = rec.order
        return self.order

    def cover(self, assignment):
        true = {self.one}
        true.update(self.values[k][assignment[k]] for k in self.values)
        for keys, terms in self.relations:
            true.add(terms[tuple(assignment[k] for k in keys)])
        for a, b, c in self.gates:
            total = int(a in true) + int(b in true)
            if c[0] == "add" and total:
                true.add(c)
            assert total == int(c in true)
        ids = {i for i in range(1, len(self.order)) if (self.tags[i] in true) != (i <= self.owners)}
        verify_cover(self.order, ids)
        return ids


def build_mixed(n, formula, size, block):
    b = Builder()
    for i in range(1, n+1):
        b.domain(i)
    for j, c in enumerate(formula):
        assert len(set(map(abs, c))) == 3
        local = []
        for k, lit in enumerate(c):
            y = ("y", j, k)
            local.append(y)
            b.domain(y)
            h = [("h", j, k, i) for i in range(size)]
            b.block(h, block)
            b.relation((abs(lit), y, h[0]), [(x, x ^ w, w) for x, w in product((0, 1), repeat=2)])
        b.clause(tuple(local), c)
    b.emit()
    return b


def incidence(order):
    at = {p: [] for w in order for p in w}
    for i, w in enumerate(order[:-1], 1):
        for p in w:
            at[p].append(i)
    return list(at.values())


def verify_cover(order, ids):
    assert all(1 <= i < len(order) for i in ids)
    assert all(sum(i in ids for i in row) == 1 for row in incidence(order))


def replay(order):
    occupied, writers, blocked = set(), [], []
    assert len(set(order)) == len(order)
    assert max(Counter(p for w in order for p in w).values()) <= 3
    for i, w in enumerate(order, 1):
        assert 1 <= len(w) <= 3
        if occupied.isdisjoint(w):
            writers.append(i)
            occupied.update(w)
        else:
            blocked.append(i)
    assert writers[-1] == len(order) and len(order[-1]) == 1
    assert all(w <= occupied for w in order)
    return writers[:-1], blocked


# Each entry (b, [x1, ..., xk]) abbreviates (-b OR -xi) for i in order, then -b.
# Proof IDs are 1-based positions before deleting the final singleton.
TWO = [(17749, [14002])]
FULL = [(14050, [15, 39, -47, 63]), (14052, [-71, -123, 23, -35, 39]),
        (14053, [-71, -123, 15, 31]), (14056, [-115, 23, 35]),
        (14059, [-59, -63, 79]), (14095, [31]), (14137, [95]),
        (14140, [63, 95]), (14185, []), (14362, []), (14368, [])]


def expand(plan):
    lines = []
    for b, guesses in plan:
        lines.extend((-b, -q) for q in guesses)
        lines.append((-b,))
    return lines


class RawCheck:
    """Unit propagation on raw ports. No compiler, ranking, or alias information."""
    def __init__(self, order):
        self.n = len(order)-1
        self.inc = [[] for _ in range(self.n+1)]
        self.units = []
        for row in incidence(order):
            assert row
            if len(row) == 1:
                self.units.append(row[0])
            for i in row:
                self.inc[i].append(row)

    def up(self, pins):
        known = set()
        queue = deque(self.units + pins)
        while queue:
            x = queue.popleft()
            if x in known:
                continue
            if -x in known:
                return None
            known.add(x)
            for row in self.inc[abs(x)]:
                if x > 0:
                    queue.extend(-j for j in row if j != x)
                else:
                    alive = [j for j in row if -j not in known]
                    if not alive:
                        return None
                    if len(alive) == 1:
                        queue.append(alive[0])
        return known

    def check(self, plan):
        # Under b, earlier (-b OR -q) propagate -q. Ignore earlier groups'
        # binary lines: their final negative units suffice.
        fixed = []
        for b, guesses in plan:
            assert 0 < b <= self.n
            pins = fixed + [b]
            for q in guesses:
                assert 1 <= abs(q) <= self.n and abs(q) != b
                assert self.up(pins+[q]) is None
                pins.append(-q)
            assert self.up(pins) is None
            fixed.append(-b)
        return self.up(fixed)


def contract(n, rows):
    """Two-way exact-one rows mean opposite truth values."""
    pairs = [[] for _ in range(n + 1)]
    for row in rows:
        if len(row) == 2:
            x, y = row
            pairs[x].append(y)
            pairs[y].append(x)
    rep = [0] * (n + 1)
    for i in range(1, n + 1):
        if rep[i]:
            continue
        rep[i] = i
        stack = [i]
        while stack:
            a = stack.pop()
            for b in pairs[a]:
                if not rep[b]:
                    rep[b] = -rep[a]
                    stack.append(b)
                elif rep[b] != -rep[a]:
                    return (None, None)
    return (rep, [tuple((rep[x] for x in row)) for row in rows if len(row) != 2])

class Propagator:

    def __init__(self, rows):
        self.rows = rows
        self.true = set()
        self.trail = []
        self.edges = defaultdict(list)
        self.rules = defaultdict(list)
        self.units = []
        self.empty = False
        for row in rows:
            if len(row) == 0:
                self.empty = True
            elif len(row) == 1:
                self.units.append(row[0])
            else:
                for i, x in enumerate(row):
                    other = row[:i] + row[i + 1:]
                    self.edges[x].extend((-y for y in other))
                    if len(other) == 1:
                        self.edges[-x].extend(other)
                    else:
                        y, z = other
                        self.rules[-x].extend(((-y, z), (-z, y)))

    def push(self, pins):
        todo = list(pins)
        t = self.true
        while todo:
            x = todo.pop()
            if x in t:
                continue
            if -x in t:
                return False
            t.add(x)
            self.trail.append(x)
            todo.extend(self.edges.get(x, ()))
            for y, z in self.rules.get(x, ()):
                if y in t:
                    todo.append(z)
        return True

    def back(self, size):
        while len(self.trail) > size:
            self.true.remove(self.trail.pop())

    def pin_test(self, b, probes):
        if not self.push([b]):
            return []
        learnt = []
        while True:
            start = len(self.trail)
            for x in probes:
                if x in self.true or -x in self.true:
                    continue
                count = len(self.trail)
                for y in (x, -x):
                    ok = self.push([y])
                    self.back(count)
                    if not ok:
                        learnt.append(y)
                        if not self.push([-y]):
                            return learnt
                        break
            if len(self.trail) == start:
                return None


def discover(order):
    """Polynomial partial rule from public ports. May stop with no exclusions.

    Compress opposite pairs. Try degree-3 representatives first. While b is
    pinned true, failed signed probes at high-incidence representatives yield
    clauses (-b OR -q). Use the resulting units to continue. Trim on the
    compressed rows, then recheck the full certificate on the original ports.
    """
    _, blocked = replay(order)
    n = len(order)-1
    rep, small = contract(n, incidence(order))
    if rep is None:
        return []
    p = Propagator(small)
    if p.empty or not p.push(p.units):
        return []
    freq = Counter(abs(x) for r in small if len(r) == 3 for x in r)
    probes = sorted((x for x in freq if freq[x] > 3), key=lambda x: (-freq[x], x))
    candidates = {}
    for i in blocked:
        candidates.setdefault(rep[i], i)
    keys = sorted(candidates, key=lambda x: (freq[abs(x)] != 3, candidates[x]))
    proof = []
    while True:
        before = len(p.trail)
        for b in keys:
            if b in p.true or -b in p.true:
                continue
            k = len(p.trail)
            guesses = p.pin_test(b, probes)
            p.back(k)
            if guesses is not None:
                proof.append((candidates[b], guesses))
                if not p.push([-b]):
                    return []
        if len(p.trail) == before:
            break

    goal = p.true.copy()

    def enough(plan):
        p.back(0)
        if not p.push(p.units):
            return False
        for i, guesses in plan:
            count = len(p.trail)
            b = rep[i]
            if p.push([b]):
                for q in guesses:
                    k = len(p.trail)
                    if p.push([q]):
                        return False
                    p.back(k)
                    if not p.push([-q]):
                        break
                else:
                    return False
            p.back(count)
            if not p.push([-b]):
                return False
        return p.true == goal

    initial = len(expand(proof))
    for j in reversed(range(len(proof))):
        shorter = proof[:j]+proof[j+1:]
        if enough(shorter):
            proof = shorter
    for j in reversed(range(len(proof))):
        b, guesses = proof[j]
        for k in reversed(range(len(guesses))):
            fewer = guesses[:k]+guesses[k+1:]
            shorter = proof[:j]+[(b, fewer)]+proof[j+1:]
            if enough(shorter):
                proof, guesses = shorter, fewer
    # The public checker is authoritative. Heuristic trimming is not a proof.
    assert RawCheck(order).check(proof) is not None
    print("Public discovery:", initial, "lines before trimming,", len(expand(proof)), "after.")
    return proof


def decode(order):
    """Read the output of the specified Boolean compiler from the public order.

    This parser is NOT a recognition test for the promises. In particular,
    reversed tuple order passes its shape checks but swaps the two readings.
    """
    writers, blocked = replay(order)
    at = defaultdict(list)
    for i in blocked:
        for port in order[i-1]:
            at[port].append(i)
    graph = defaultdict(list)
    gates = []
    for i in writers:
        p, q = order[i-1]
        a, b = sorted((at[p], at[q]), key=len)
        assert len(a) == 1
        if len(b) == 1:
            graph[a[0]].append(b[0])
            graph[b[0]].append(a[0])
        else:
            assert len(b) == 2
            gates.append((a[0], b[0], b[1]))
    signal = {}
    copies = defaultdict(set)
    for i in blocked:
        if i not in signal:
            stack = [i]
            while stack:
                j = stack.pop()
                if j not in signal:
                    signal[j] = i
                    copies[i].add(j)
                    stack.extend(graph[j])
    d, = order[-1]
    end, = at[d]
    one = signal[end]
    incoming = defaultdict(list)
    for c, a, b in gates:
        incoming[signal[c]].append((signal[a], signal[b]))
    variable = {}
    for a, b in incoming[one]:
        variable[a] = variable[b] = min(a, b)

    def inputs(pair, depth=0):
        """First two terms unordered. Further terms occur in order."""
        assert depth <= 2
        a, b = pair
        if b in incoming:
            a, b = b, a
        assert b not in incoming
        if a not in incoming:
            return [a, b]
        rule, = incoming[a]
        return inputs(rule, depth+1) + [b]

    projections = defaultdict(list)
    sizes = defaultdict(list)
    terminals = []
    for r in variable:
        for pair in incoming.get(r, ()):
            leaves = inputs(pair)
            for leaf in leaves:
                projections[leaf].append(r)
            sizes[r].append(len(leaves))
            if len(leaves) == 4:
                terminals.append((r, leaves[-1]))
    # A length-four slice contains all assignments to the other two bits.
    # In forward lexicographic order its terminal tuple has 1 in both.
    rail1 = {}
    for r, t in terminals:
        for other in projections[t]:
            v = variable[other]
            if v != variable[r]:
                assert rail1.setdefault(v, other) == other

    short, long = set(), set()
    for rails in projections.values():
        scope = tuple(sorted(variable[r] for r in rails))
        assert len(set(scope)) == 3
        (long if all(v in rail1 for v in scope) else short).add(scope)
    links = {}
    for triple in short:
        x, = [v for v in triple if v not in rail1]
        a, b = [v for v in triple if v != x]
        links[a] = x, b
        links[b] = x, a
    # In a private clause at most one variable belongs to an XOR relation.
    # In a source clause all three do. Every occurrence has its own y.
    source = []
    for triple in sorted(long):
        if all(y in links for y in triple):
            clause = []
            for y in triple:
                x, w = links[y]
                s, = [v for v in sizes[rail1[y]] if v > 2]
                assert s in (3, 4)
                clause.append((x, int(s == 4), rail1[w]))
            assert len({x for x, _, _ in clause}) == 3
            source.append(clause)
    return source, rail1, copies


def batch(order, *, return_assignment=False):
    """Read the forward-order compile_boolean wiring. Each original clause has
    three distinct variables. Each occurrence has a separate Boolean block
    whose tap admits both values. The test driver also exercises fixed taps
    on a satisfiable one-clause input. General block recognition is out of scope."""
    source, _, copies = decode(order)
    assert source
    assignment = {}

    def cost():
        # Eight times the expected number of false clauses.
        result = 0
        for c in source:
            if not any(assignment.get(x) == bit for x, bit, _ in c):
                result += 8 >> sum(x not in assignment for x, _, _ in c)
        return result

    variables = sorted({x for c in source for x, _, _ in c})
    # Deterministic tie rule: use the all-zero assignment if already good enough.
    assignment = dict.fromkeys(variables, 0)
    if cost() <= len(source):
        variables = []
    else:
        assignment.clear()
    for x in variables:
        assignment[x] = 0
        a = cost()
        assignment[x] = 1
        if a <= cost():
            assignment[x] = 0
    chosen, spare = set(), set()
    for c in source:
        chosen.update(t for _, _, t in c)
        if not any(assignment[x] == bit for x, bit, _ in c):
            spare.add(c[0][2])
    chosen -= spare
    assert len(chosen)+len(spare) == 3*len(source)
    assert len(spare) <= len(source)//8
    result = chosen, spare, {i for t in chosen for i in copies[t]}
    return (*result, assignment) if return_assignment else result


def shuffle(order, seed):
    writers, blocked = replay(order)
    rng = Random(seed)
    rng.shuffle(writers)
    rng.shuffle(blocked)
    seq = writers + blocked + [len(order)]
    labels = sorted({p for w in order for p in w})
    rng.shuffle(labels)
    return tuple(frozenset(labels[p] for p in order[i-1]) for i in seq), [None]+seq


def check_pure(reverse):
    b = Builder()
    b.block(range(1, 32), fixture_clauses(), reverse)
    order = b.emit()
    check = RawCheck(order)
    if not reverse:
        assert order[17748] == {10123, 10127} and order[14001] == {131, 135}
        assert check.up([17749]) is not None
        assert check.up([17749, 14002]) is None and check.up([17749, -14002]) is None
        assert -17749 in check.check(TWO)
        known = check.check(FULL)
        assert len(known) == len(order)-1 == 28089
        cover = {x for x in known if x > 0}
        verify_cover(order, cover)
        _, blocked = replay(order)
        assert 17749 in blocked and 14002 in blocked
        safe = set(blocked) - cover
        assert len(blocked) == 14138 and len(safe) == 9288
        assert len(cover) == 13642
        assert len(expand(FULL)) == 34 and len(FULL) == 11
        print("Raw RUP: 2 lines for -17749. Full: 23 binary + 11 units.")
        print("Forced flags: 28089. Writers: 13642. Safe blocked: 9288 of 14138.")
    else:
        # Reordering the allowed tuples is a bijection on covers and changes
        # internal prefix sums. The same unique word still lifts.
        cover = b.cover(dict.fromkeys(range(1, 32), 0))
    assert cover == b.cover(dict.fromkeys(range(1, 32), 0))
    for seed in [None, 71, 712]:
        vis, orig = (order, list(range(len(order)+1))) if seed is None else shuffle(order, seed)
        _, ones, copies = decode(vis)
        picked = {orig[i] for s in ones.values() for i in copies[s]}
        assert len(ones) == 31 and len(picked) == 992
        assert len(picked & cover) == 992*int(reverse)
    print("Reverse" if reverse else "Forward", "tuple order:", len(picked & cover),
          "of 992 labels in the unique cover. Two relabelings checked.")
    return b


CUBE = [tuple(i*s for i, s in enumerate(signs, 1)) for signs in product((-1, 1), repeat=3)]
# The eight clauses forbid all eight words. Remove the clauses blocking
# 000 or 111 to make the two-word block. Its tap can take both values.
FREE = CUBE[1:-1]
ZERO = CUBE[:-1]


def eval_cnf(f, values):
    return all(any(values[abs(t)] == (t > 0) for t in row) for row in f)


def lifted(b, f, x, toggles):
    # For ZERO and FREE we may take all three private bits equal to the tap.
    values = dict(x)
    for j, c in enumerate(f):
        for k, lit in enumerate(c):
            w = int((j, k) in toggles)
            values["y", j, k] = x[abs(lit)] ^ w
            for h in range(3):
                values["h", j, k, h] = w
    return b.cover(values)


def check_batch():
    words = [dict(enumerate(w, 1)) for w in BITS]
    assert [w for w in words if eval_cnf(FREE, w)] == [words[0], words[-1]]
    assert [w for w in words if eval_cnf(ZERO, w)] == [words[0]]
    assert not any(eval_cnf(CUBE, w) for w in words)
    b = build_mixed(3, CUBE, 3, FREE)
    for seed in (None, 71, 712):
        o, original = (b.order, list(range(len(b.order)+1))) if seed is None else shuffle(b.order, seed)
        chosen, spare, dropped = batch(o)
        assert (len(chosen), len(spare)) == (23, 1)
        assert all(b.tags[original[i]][0] == "bit" and b.tags[original[i]][2] == 1
                   and b.tags[original[i]][1][0] == "h" and b.tags[original[i]][1][-1] == 0 for i in dropped)
        key = b.tags[original[next(iter(spare))]][1]
        j, k = key[1:3]
        # Exactly one assignment falsifies clause j and satisfies the other seven.
        x, = [w for w in words if not eval_cnf([CUBE[j]], w)]
        cover = lifted(b, CUBE, x, {(j, k)})
        assert cover.isdisjoint({original[i] for i in dropped})
        keep = [i for i in range(1, len(o)+1) if i not in dropped]
        reduced = [o[i-1] for i in keep]
        replay(reduced)
        verify_cover(reduced, {u for u, i in enumerate(keep, 1) if original[i] in cover})
    print("Flexible block: removed 23 of 24 tap-one groups,", len(dropped),
          "blocked lessons. The last group is necessary. Two relabelings checked.")
    # Exercise the conditional-expectation branch, including repeated scopes.
    # This formula contains at least two all-positive clauses, so the zero candidate fails.
    test_f = CUBE+[(1, 2, 3), (2, 3, 4), (1, -3, 4), (-2, -3, -4)]
    q = build_mixed(4, test_f, 3, FREE)
    public, orig = shuffle(q.order, 2026)
    chosen, spare, dropped, assignment = batch(public, return_assignment=True)
    x = {q.tags[orig[i]][1]: val for i, val in assignment.items()}
    toggles = {q.tags[orig[s]][1][1:3] for s in spare}
    assert len(toggles) == 1 and len(chosen) == 35
    assert lifted(q, test_f, x, toggles).isdisjoint({orig[i] for i in dropped})
    print("Conditional expectations: removed 35 of 36 groups and checked a surviving cover.")
    # Exercise multiple shared variables and signs, with the 31-bit block.
    t = build_mixed(3, [(1, -2, 3)], 31, fixture_clauses())
    o, orig = shuffle(t.order, 71)
    chosen, spare, drop = batch(o)
    assert len(chosen) == 3 and not spare
    assert {t.tags[orig[i]] for i in drop} == {("bit", ("h", 0, k, 0), 1) for k in range(3)}
    print("31-bit private blocks: 3 of 3 tap-one groups identified after relabeling.")
    return b


def guard(n, f):
    """F -> G. With all switches frozen, G is satisfiable exactly when F is."""
    assert len(f) >= 2
    z, u, v = n+1, n+2, n+3
    g = [(z, i*u, j*v) for i, j in product((1, -1), repeat=2)]
    for j, (a, b, c) in enumerate(f):
        t = n+4+j
        g.extend([(-z, a, t), (-t, b, c)])
    return n+3+len(f), g


def check_guard():
    # Project the two ternary clauses through their fresh variable.
    for z, a, b, c in product((0, 1), repeat=4):
        assert any((not z or a or t) and (not t or b or c)
                   for t in (0, 1)) == bool(not z or a or b or c)
    # Exhaust every subset of >=2 of the 8 distinct clauses on 3 bits.
    words = [dict(enumerate(w, 1)) for w in BITS]
    counts = Counter()
    for mask in range(256):
        f = [c for j, c in enumerate(CUBE) if mask >> j & 1]
        if len(f) < 2:
            continue
        n, g = guard(3, f)
        sat = any(eval_cnf(f, w) for w in words)
        assert not eval_cnf([g[0]], dict.fromkeys(range(1, n+1), 0))
        assert eval_cnf(g[1:], dict.fromkeys(range(1, n+1), 0))
        # Independent maximisation over each fresh variable, one per pair.
        def possible(row):
            if not eval_cnf(g[:4], row):
                return False
            return all(any(eval_cnf(g[i:i+2], row | {g[i][2]: t}) for t in (0, 1))
                       for i in range(4, len(g), 2))
        assert sat == any(possible(dict(enumerate(val, 1))) for val in product((0, 1), repeat=6))
        counts[sat] += 1
    assert (counts[True], counts[False]) == (246, 1)
    print("Guard: 247 source formulas checked by projection (246 SAT, 1 UNSAT).")
    # Full port-level controls. A second UNSAT family uses two disjoint cubes.
    for n0, f in [(3, CUBE[:2]), (3, CUBE[:-1]), (3, CUBE),
                  (6, CUBE
                   + [tuple((1 if l > 0 else -1)*(abs(l)+3) for l in c) for c in CUBE])]:
        n, g = guard(n0, f)
        b = build_mixed(n, g, 3, FREE)
        chosen, spare, drop = batch(b.order)
        assert len(spare) == 1 and len(chosen) == 3*len(g)-1
        left, = spare
        assert b.tags[left][0] == "bit" and b.tags[left][2] == 1
        kind, j, k, h = b.tags[left][1]
        assert (kind, j, h) == ("h", 0, 0)
        x0 = dict.fromkeys(range(1, n+1), 0)
        initial = lifted(b, g, x0, {(0, k)})
        assert initial.isdisjoint(drop) and left in initial
        keep = [i for i in range(1, len(b.order)+1) if i not in drop]
        residual = [b.order[i-1] for i in keep]
        _, blocked = replay(residual)
        assert keep.index(left)+1 in blocked
        verify_cover(residual, {a for a, i in enumerate(keep, 1) if i in initial})
        # At the outset even this final group could be dropped on its own.
        alt = lifted(b, g, x0, {(0, (k+1) % 3)})
        assert left not in alt
        words = (dict(enumerate(val, 1)) for val in product((0, 1), repeat=n0))
        witness = next((word for word in words if eval_cnf(f, word)), None)
        if witness is not None:
            x = x0 | witness | {n0+1: 1}
            for offset, row in enumerate(f):
                x[n0+4+offset] = int(witness[abs(row[0])] != (row[0] > 0))
            final = lifted(b, g, x, set())
            assert final.isdisjoint(drop | {left})
            keep.remove(left)
            verify_cover([b.order[i-1] for i in keep],
                         {a for a, i in enumerate(keep, 1) if i in final})
        print("Guard ports:", len(incidence(b.order)), "groups frozen:", len(chosen),
              "last safe:", witness is not None)


def crosscheck(pure, mixed):
    t = Tables()
    add_block(t, range(1, 32), fixture_clauses())
    rec = wire_gates(t)[0]
    assert pure.order == rec.order
    assert mixed.order == wire_gates(compile_boolean(3, CUBE, 3, FREE))[0].order
    n, rows = len(rec.order)-1, incidence(rec.order)
    assert not check_steps(n, rows, [(-17749,)])
    for plan in (TWO, FULL):
        assert check_steps(n, rows, expand(plan))
    print("Repository wiring agrees and both certificates pass.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--discover", action="store_true", help="Regenerate the 34-line proof from public rows")
    args = p.parse_args()
    pure = check_pure(False)
    if args.discover:
        assert discover(pure.order) == FULL
    check_pure(True)
    mixed = check_batch()
    check_guard()
    crosscheck(pure, mixed)
    print("All checks passed.")


if __name__ == "__main__":
    main()
