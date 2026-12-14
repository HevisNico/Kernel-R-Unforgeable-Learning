"""Use polynomial defect identities to certify simultaneous deletions.

run returns repaired, impossible or unknown. Unknown is an abstention.
The test driver optionally tries transport certificates after abstention.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from random import Random

from model import (
    Builder, Energy, GF, ONE, Record, ZERO, add_all, bit, cycle, defect_rows, evaluate,
    exact, form, graph_instance, independent, jacobian_row, kernel, mul, pair_tables,
    positions, val,
)


@dataclass(frozen=True)
class Packet:
    equations: tuple     # tuples of public port IDs
    polynomial: frozenset


def verify_packets(E, packets):
    """Each list (size 1, 2 or 3) must have both OR and XOR equal to Q."""
    errors = defect_rows(E)
    seen = set()
    for packet in packets:
        if not packet.equations or not packet.polynomial:
            return False
        for ids in packet.equations:
            if not 1 <= len(ids) <= 3 or any(i not in errors for i in ids):
                return False
            union, parity = ZERO, ZERO
            for i in ids:
                u = errors[i]
                union = union ^ u ^ mul(union, u)
                parity = parity ^ u
            if union != parity or parity != packet.polynomial:
                return False
            seen.update(ids)
    return seen == set(errors)


def compress(E):
    """First recognize paired complementary margins, then triples whose
    pairwise intersections agree. Always keep any unmatched error itself."""
    err = defect_rows(E)
    left = set(err)
    groups = []
    def use(proposals, minimum):
        def weight(p):
            return len(set().union(*proposals[p]))
        for p in sorted(proposals, key=lambda a: (-weight(a), tuple(sorted(a)))):
            pieces = tuple(sorted(part for part in proposals[p] if left.issuperset(part)))
            if not pieces:
                continue
            used = set().union(*pieces)
            if len(used) >= minimum:
                groups.append(Packet(pieces, p))
                left.difference_update(used)

    # Sharing a literal with opposite signs makes two bad events disjoint.
    proposals, occurrences = defaultdict(set), defaultdict(list)
    for i in sorted(left):
        for j in E.at[i]:
            f = E.forms[j]
            if f >= 2:
                for other in occurrences[f ^ 1]:
                    proposals[err[other] ^ err[i]].add((other, i))
                occurrences[f].append(i)
    use(proposals, 4)

    # For any three events, XOR equals OR iff exactly two never occur.
    # Equal pair intersections certify this in the Boolean polynomial ring.
    proposals = defaultdict(set)
    # A deterministic cost guard on discovery only. It never loses a row.
    if len(left) <= 96:
        pool = sorted(left)
        prods = {(i, j): mul(err[i], err[j]) for i, j in combinations(pool, 2)}
        for i, j, k in combinations(pool, 3):
            if prods[i, j] == prods[j, k] == prods[i, k]:
                proposals[err[i] ^ err[j] ^ err[k]].add((i, j, k))
        use(proposals, 6)
    for i in sorted(left):
        groups.append(Packet(((i,),), err[i]))
    assert verify_packets(E, groups)
    return tuple(groups)


def compile_record(rec):
    E = Energy(rec)
    if not E.consistent:
        return E, (), (ONE,)
    packets = compress(E)
    equations = independent(p.polynomial for p in packets)
    return E, packets, equations


def coefficients(q):
    out = defaultdict(int)
    for i, p in enumerate(q):
        for a in p:
            out[a] |= 1 << i
    return dict(out)


def qvalue(q, z):
    return sum(evaluate(p, z) << i for i, p in enumerate(q))


def radical(q, n, impose_linear=False):
    """Radical of all polar forms, optionally killing the linear part there."""
    rows = []
    for p in q:
        linear = 0
        a = defaultdict(int)
        for mask in p:
            if mask.bit_count() == 2:
                u = mask & -mask
                v = mask ^ u
                a[u] ^= v
                a[v] ^= u
            elif mask:
                linear ^= mask
        rows.extend(a.values())
        if impose_linear:
            rows.append(linear)
    return kernel(rows, n)


def project_output(q, codomain):
    """Q modulo the image I, in a reduced output basis."""
    polys = defaultdict(set)
    for u, a in coefficients(q).items():
        for i in positions(codomain.full_reduce(a)):
            polys[i].add(u)
    return independent(frozenset(p) for p in polys.values())


def choose_coordinates(E, space, vanish=()):
    """Maximal independent public blocked flags on a specified space.
    Return coordinates and directions dual to them, so they can be zeroed."""
    ids = []
    mat = GF()
    for j in sorted(E.blocked):
        a = E.forms[j] >> 1
        if any(bit(a & v) for v in vanish):
            continue
        w = sum(bit(a & v) << i for i, v in enumerate(space))
        if mat.reduce(w)[0]:
            mat.append(w, 1 << len(ids))
            ids.append(j)
    dual = [0]*len(ids)
    rhs = [0]*len(space)
    for j in sorted(mat.rows):
        a, b = mat.rows[j]
        rhs[j] = b ^ add_all(rhs[t] for t in positions(a ^ (1 << j)))
        for k in positions(rhs[j]):
            dual[k] ^= space[j]
    return tuple(zip(ids, dual))


@dataclass
class Orbit:
    q: tuple
    R: tuple
    U: tuple
    K: tuple
    I: GF
    primary: tuple
    secondary: tuple

    @property
    def exponent(self):
        return len(self.U) - len(self.I.rows)

    @property
    def targets(self):
        return tuple(j for j, _ in self.primary + self.secondary)

    def move(self, E, z):
        d = add_all(v for i, v in self.primary if E.x(i, z))
        residual, repair = self.I.reduce(qvalue(self.q, z ^ d) ^ qvalue(self.q, z))
        if residual:
            raise ArithmeticError('Unliftable movement')
        y = z ^ d ^ repair
        y ^= add_all(v for i, v in self.secondary if E.x(i, y))
        return y

    def translate(self, z, d):
        """One preset d in U. Its realized displacement can depend on z."""
        residual, correction = self.I.reduce(qvalue(self.q, z ^ d) ^ qvalue(self.q, z))
        if residual:
            raise ArithmeticError('Wrong direction')
        return z ^ d ^ correction


def orbits(E, q):
    R = radical(q, E.n)
    I = GF()
    K = []
    base = qvalue(q, 0)
    for v in R:
        a, b = I.reduce(qvalue(q, v) ^ base, v)
        if a:
            I.append(a, b)
        else:
            K.append(b)
    U = radical(project_output(q, I), E.n, impose_linear=True)
    return Orbit(q, R, U, tuple(K), I,
                 choose_coordinates(E, U, R), choose_coordinates(E, K))


def verify_orbit(E, packets, proof):
    """Verify sufficient conditions for the whole batch. No need to evaluate
    on a sample of assignments or trust the selector's claims of maximality."""
    if not E.consistent or not verify_packets(E, packets):
        return False
    q = independent(g.polynomial for g in packets)
    if proof.q != q or len(set(proof.targets)) != len(proof.targets):
        return False
    if not set(proof.targets) <= E.blocked or not proof.targets:
        return False
    valid = lambda v: 0 <= v < (1 << E.n)
    # Every pivot has a certified constant effect. This suffices even if
    # the proposed subspace of corrections is not the full radical.
    for j, (a, v) in proof.I.rows.items():
        if j != a.bit_length()-1 or not a or not valid(v):
            return False
        for k, p in enumerate(q):
            if jacobian_row(p, v) != (a >> k & 1):
                return False
    reduced = project_output(q, proof.I)
    for _, v in proof.primary:
        if not valid(v) or any(jacobian_row(p, v) for p in reduced):
            return False
    for _, v in proof.secondary:
        if not valid(v) or any(jacobian_row(p, v) for p in q):
            return False
    for batch in (proof.primary, proof.secondary):
        for j, _ in batch:
            a = E.forms[j] >> 1
            if any(bit(a & v) != (i == j) for i, v in batch):
                return False
    for j, _ in proof.primary:
        a = E.forms[j] >> 1
        if any(bit(a & v) for _, v in proof.I.rows.values()):
            return False
        if any(bit(a & v) for _, v in proof.secondary):
            return False
    return True


def normalize(rec):
    """Return a simultaneous deletion certificate, or None on abstention."""
    E, packets, q = compile_record(rec)
    if not E.consistent or not E.pairs:
        return None
    proof = orbits(E, q)
    if not proof.targets:
        return None
    if not verify_orbit(E, packets, proof):
        raise ArithmeticError('Invalid proof')
    return tuple(E.lessons[i] for i in proof.targets), proof


def jacobian(q, d):
    return tuple(jacobian_row(p, d) for p in q)


def response_column(diff):
    """If the vector of affine derivatives takes values in a nonzero line
    {0,c}, return c and its scalar affine coefficient. Otherwise None."""
    f = next((a for a in diff if a), 0)
    if not f or any(a and a != f for a in diff):
        return None
    return sum(1 << j for j, a in enumerate(diff) if a), f


@dataclass(frozen=True)
class Elimination:
    directions: tuple
    line: int
    # Public blocked flags dual to these directions. Diagnostic only.
    indices: tuple


def private_step(q, axes):
    """A private constant derivative, or a private two-direction square."""
    candidates = defaultdict(list)
    for i, d in reversed(axes):
        col = response_column(jacobian(q, d))
        if col:
            c, f = col
            if f == 1:
                return Elimination((d,), c, (i,))
            candidates[c].append((i, d, f))
    for c, group in candidates.items():
        for (i, d, f), (j, e, _) in combinations(group, 2):
            if bit((f >> 1) & e):
                return Elimination((d, e), c, (i, j))
    return None


def quotient(q, line):
    D = GF()
    D.append(line)
    return project_output(q, D)


@dataclass
class Batch:
    steps: tuple
    free: tuple
    core: tuple

    @property
    def targets(self):
        return tuple(j for j, _ in self.free)

    def move(self, E, q, z):
        """For testing: lift a hypothetical cover after setting all targets to zero."""
        if qvalue(q, z):
            raise ValueError('This replay expects a valid input cover')
        y = z ^ add_all(d for i, d in self.free if E.x(i, z))
        history = []
        for step in self.steps:
            history.append((q, step))
            q = quotient(q, step.line)
        for previous, step in reversed(history):
            ds = step.directions
            options = [0, ds[0]] if len(ds) == 1 else [0, ds[0], ds[1], ds[0] ^ ds[1]]
            y = next(y ^ d for d in options if qvalue(previous, y ^ d) == 0)
        return y


def verify_batch(E, packets, batch):
    if not E.consistent or not verify_packets(E, packets) or not batch.free:
        return False
    if len(set(batch.targets)) != len(batch.targets) or not set(batch.targets) <= E.blocked:
        return False
    q = independent(p.polynomial for p in packets)
    valid = lambda v: 0 < v < (1 << E.n)
    if len(batch.steps) > len(q):
        return False
    for step in batch.steps:
        ds, c = step.directions, step.line
        if not (0 < c < 1 << len(q)) or len(ds) not in (1, 2):
            return False
        for d in ds:
            if not valid(d) or any(bit((E.forms[j] >> 1) & d) for j in batch.targets):
                return False
            if any(jacobian_row(p, d) for p in quotient(q, c)):
                return False
        if len(ds) == 1:
            if any(jacobian_row(p, ds[0]) != ((c >> j) & 1) for j, p in enumerate(q)):
                return False
        else:
            corners = [0, ds[0], ds[1], ds[0] ^ ds[1]]
            if add_all(qvalue(q, u) for u in corners) != c:
                return False
        q = quotient(q, c)
    if batch.core != q:
        return False
    for i, d in batch.free:
        if not valid(d) or any(jacobian_row(p, d) for p in q):
            return False
        if any(bit((E.forms[j] >> 1) & d) != (j == i) for j in batch.targets):
            return False
    return True


def eliminate(E, packets, q):
    """Select as many independent blocked flags as possible. They span all
    affine directions, since each old owner's bit follows from the blocked bits.
    Discover qualifying squares in those coordinates, projecting out one
    response at a time. This is not a complete search for all possible bases."""
    axes = list(choose_coordinates(E, [1 << i for i in range(E.n)]))
    assert len(axes) == E.n
    history = []
    while q:
        step = private_step(q, axes)
        if step is None:
            break
        history.append(step)
        axes = [(i, v) for i, v in axes if i not in step.indices]
        q = quotient(q, step.line)
    free = tuple((i, v) for i, v in axes if not any(jacobian(q, v)))
    if not free:
        return None
    batch = Batch(tuple(history), free, q)
    if not verify_batch(E, packets, batch):
        raise ArithmeticError('Rejected square certificate')
    return batch


def two_shifts(E, q, target):
    """For a single quadratic, try one or two constant shifts.
    Combine a fixed toggle d with p satisfying B(p,.) = target's linear
    part and q(p)+q(0) = target's pinned RHS. Then use d or d XOR p."""
    if len(q) != 1:
        return None
    p, f = q[0], E.forms[target]
    a = f >> 1
    if not a:
        return None
    d = a & -a
    rows = GF()
    for i in range(E.n):
        if not rows.append(jacobian_row(p, 1 << i) >> 1, (a >> i) & 1):
            return None
    v = rows.point()
    desired = 1 ^ (f & 1)
    if (jacobian_row(p, v) & 1) != desired:
        extra = next((r for r in radical(q, E.n) if jacobian_row(p, r) == 1), None)
        if extra is None:
            return None
        v ^= extra
    alt = d ^ v
    # On f=1, exactly one derivative is zero.
    assert bit(a & d) == bit(a & alt) == 1
    assert jacobian_row(p, d) ^ jacobian_row(p, alt) == f
    return (d, alt)


def choose_batch(rec):
    """First structural batch of compatible supports. Empty = abstention."""
    E, packets, q = compile_record(rec)
    if not E.consistent or not E.pairs:
        return ()
    o = orbits(E, q)
    if o.targets:
        if not verify_orbit(E, packets, o):
            raise ArithmeticError('Invalid orbit proof')
        return tuple(E.lessons[i] for i in o.targets)
    other = eliminate(E, packets, q)
    return () if other is None else tuple(E.lessons[i] for i in other.targets)


def linear_implications(E, q):
    """Keep vector-space consequences of writer equations over the monomials.
    This refutation is only sufficient, unless the whole system is affine."""
    pivots = {}
    def reduce(p):
        while p:
            a = max(p)
            if a not in pivots:
                break
            p = p ^ pivots[a]
        return p
    for p in q:
        p = reduce(p)
        if p:
            pivots[max(p)] = p
    if not reduce(ONE):
        return None
    return tuple(i for i in sorted(E.blocked) if not reduce(form(E.forms[i])))


def stage(E, packets, q):
    """Never use a previous cover. A stop is either final or explicit abstention."""
    if not E.consistent:
        return 'impossible', ()
    if not E.pairs:
        assert not q
        return 'terminal', ()
    forced = linear_implications(E, q)
    if forced is None:
        return 'impossible', ()
    if forced:
        return 'zero', forced
    o = orbits(E, q)
    if o.targets:
        if not verify_orbit(E, packets, o):
            raise ArithmeticError('Invalid orbit proof')
        return 'orbit', o.targets
    b = eliminate(E, packets, q)
    if b:
        return 'square', b.targets
    for i in sorted(E.blocked):
        f = E.forms[i]
        if f >= 2 and all(not mul(ONE ^ form(f), p) for p in q):
            # Every parity state with this flag off is a genuine repair.
            return 'face', (i,)
        if two_shifts(E, q, i):
            return 'two shifts', (i,)
    return 'unknown', ()


def run(rec, transport=None):
    """Return (status, witness or None, log), including a fresh solve after
    each batch. Status 'unknown' never counts as infeasibility."""
    log = []
    while True:
        E, p, q = compile_record(rec)
        how, ids = stage(E, p, q)
        if how == 'unknown' and transport is not None:
            extra = transport.choose(rec)
            if extra is not None:
                how, ids = 'transport', (E.lessons.index(extra),)
        if how == 'terminal':
            assert exact(E, 0)
            return 'repaired', E.lift(0), log
        if not ids:
            return how, None, log
        gone = frozenset(E.lessons[i] for i in ids)
        assert len(gone) == len(ids) and gone <= set(rec.blocked)
        log.append((how, gone))
        rec = Record(s for s in rec.order if s not in gone)


def log_sizes(log):
    return [(kind, len(dropped)) for kind, dropped in log]


# Examples and independent finite tests. Public routines above do not use labels.
def mixed(n, edges, r, shuffle=None):
    """Three-colouring plus r free bits. Add all pairs of free bits and
    a table between each bit and a live colour indicator in the graph."""
    t = Builder()
    for i in range(n):
        t.plus(('v', i, 0), ('v', i, 1), ('partial', i))
        t.plus(('partial', i), ('v', i, 2), t.one)
    for i, j in edges:
        for a in range(3):
            t.plus(('v', i, a), ('v', j, a), ('edge', i, j, a))
    for j in range(r):
        t.plus(('bit', j, 0), ('bit', j, 1), t.one)

    def table(key, x0, x1, y0, y1):
        a, b, c, u = (('joint', key, s) for s in range(4))
        t.plus(a, b, x0)
        t.plus(c, u, x1)
        t.plus(a, c, y0)
        t.plus(b, u, y1)

    for i, j in combinations(range(r), 2):
        table((i, j), ('bit', i, 0), ('bit', i, 1), ('bit', j, 0), ('bit', j, 1))
    for j in range(r):
        i = j % n
        table(('cross', j), ('bit', j, 0), ('bit', j, 1), ('partial', i), ('v', i, 2))
    return t.wire(shuffle)[0]


def eight():
    return Record([{1, 2}, {3, 4}, {5, 6}, {7}, {1, 4}, {0, 2, 3}, {6}, {4, 6},
                   {1, 5}, {3, 5}, {2}, {0, 7}, {0}])


def check_small(rec, covers=None, stats=None):
    """Enumerate only to test the predictions; never used by a selector."""
    E, pieces, Q = compile_record(rec)
    if stats is not None:
        stats['references'] += 1
        stats['conflicts'] += bool(E.pairs)
        stats['repairable_conflict'] += bool(E.pairs and covers)
    if not E.consistent:
        assert not covers
        return
    assert verify_packets(E, pieces)
    o = orbits(E, Q)
    if o.targets:
        assert verify_orbit(E, pieces, o)
    batch = eliminate(E, pieces, Q)
    Y = []
    destinations = set()
    for z in range(1 << E.n):
        ok = exact(E, z)
        assert ok == (qvalue(Q, z) == 0)
        if ok:
            Y.append(z)
        if o.targets:
            z1 = o.move(E, z)
            assert qvalue(Q, z1) == qvalue(Q, z)
            assert not any(E.x(i, z1) for i in o.targets)
            assert o.move(E, z1) == z1
        if ok and batch:
            z2 = batch.move(E, Q, z)
            assert exact(E, z2) and not any(E.x(i, z2) for i in batch.targets)
        if ok and o.targets:
            destinations.add(z1)
    if covers is not None:
        assert {E.lift(z) for z in Y} == covers
    assert len(Y) % (1 << o.exponent) == 0
    if o.targets:
        assert len(destinations) == (len(Y) >> len(o.targets))
    if stats is not None and E.pairs:
        found = max(len(o.targets), len(batch.targets) if batch else 0)
        stats['states'] += 1 << E.n
        stats['orbit'] += bool(o.targets)
        stats['square'] += bool(batch)
        stats['either'] += bool(found)
        stats['at_least_two'] += found >= 2
        stats['repairable_with_batch'] += bool(found and Y)
        stats['repairable_multi'] += bool(found >= 2 and Y)
    return Y


def test_eight():
    r = eight()
    E, packets, q = compile_record(r)
    assert check_small(r) == [0, 1, 2, 7, 8, 12]
    assert len(packets) == 1 and q == (frozenset((3, 4, 9, 10, 12)),)
    assert set(packets[0].equations) == {(1, 3, 6), (2, 4, 5)}
    shifts = two_shifts(E, q, 6)
    assert shifts == (1, 3)
    b = eliminate(E, packets, q)
    assert b.targets == (4, 5) and b.steps[0].directions == (6, 5)
    counts = Counter()
    for z in range(16):
        if E.x(6, z):
            applicable = [d for d in shifts if qvalue(q, z) == qvalue(q, z ^ d)]
            assert applicable == [3 if bit(z & 10) else 1]
            assert not E.x(6, z ^ applicable[0])
        if exact(E, z):
            counts[E.x(4, z), E.x(5, z)] += 1
    assert counts == {(0, 0):3, (0, 1):1, (1, 0):1, (1, 1):1}
    reduced = r
    for s in choose_batch(r):
        reduced = reduced.without(s)
    assert len(check_small(reduced)) == 3
    # Deliberately change a certificate. Both changes must be rejected.
    bad = Batch((Elimination((6, 6), 1, (7, 7)),), b.free, b.core)
    assert not verify_batch(E, packets, bad)
    assert not verify_packets(E, (Packet(((1, 2, 3), (4, 5, 6)), q[0]),))
    status, witness, log = run(r)
    assert status == 'repaired' and witness == {frozenset(s) for s in ({0, 7}, {4, 6}, {3, 5}, {1, 2})}
    print('Eight ports: two compatible deletions; repair counts', sorted(counts.items()))
    print('Full eight-port run:', status, log_sizes(log), sorted(tuple(sorted(s)) for s in witness))


def test_derivatives():
    rng = Random(191)
    count = 0
    for n in range(1, 8):
        monomials = [i for i in range(1 << n) if i.bit_count() <= 2]
        for j in range(50):
            p = frozenset(a for a in monomials if rng.randrange(2))
            d = rng.randrange(1 << n)
            diff = jacobian_row(p, d)
            for z in range(1 << n):
                assert val(diff, z) == evaluate(p, z) ^ evaluate(p, z ^ d)
                count += 1
    print('Affine derivatives, direct evaluations:', count)


def test_families(large):
    for k in (3, 4, 8, 12) + ((16, 24, 32) if large else ()):
        r, _ = pair_tables(k, 100+k)
        E, packets, q = compile_record(r)
        proof = orbits(E, q)
        assert verify_orbit(E, packets, proof)
        assert len(proof.targets) == proof.exponent == k
        assert E.n == k*(k+1)//2 and len(q) == k*(k-1)//2
        if k <= 4:
            Y = check_small(r)
            assert len(Y) == 1 << k
            assert len({x ^ y for x, y in combinations(Y, 2)}) == len(Y)*(len(Y)-1)//2
            assert min(sum(E.x(i, z) for z in Y) for i in E.blocked) == 1 << (k-2)
            # All actions, the whole parity space, including non-covers.
            for x in range(1 << E.n):
                for v in proof.U:
                    y = proof.translate(x, v)
                    assert qvalue(q, x) == qvalue(q, y) and proof.translate(y, v) == x
        print('Pair tables:', k, 'ports', len(r.ports), 'parity dimension', E.n,
              'packed equations', len(q), 'batch', len(proof.targets), 'minimum changes', 1 << (k-2))
    status, witness, log = run(r)
    assert status == 'repaired' and len(log) == 2 and len(log[0][1]) == k
    assert sum(map(len, witness)) == len(r.ports) and frozenset().union(*witness) == r.ports
    print('Full pair-table run:', k, status, log_sizes(log), 'cover size', len(witness))
    cases = [(3, cycle(3), 2), (4, list(combinations(range(4), 2)), 2),
             (4, cycle(4), 8), (10, cycle(10), 12)]
    if large:
        cases.append((20, cycle(20), 16))
    for n, edges, r in cases:
        rec = mixed(n, edges, r, 124)
        E, p, q = compile_record(rec)
        o = orbits(E, q)
        assert verify_orbit(E, p, o)
        assert len(o.targets) == o.exponent == r
        if r == 2:
            Y = check_small(rec)
            assert len(Y) == (24 if n == 3 else 0)
            status, _, log = run(rec)
            assert status == 'unknown'
            print('Unknown remainder, coupled graph', n, 'true number of repairs before', len(Y), 'batches', log_sizes(log))
        print('Coupled graph:', n, 'vertices', len(edges), 'edges,', len(rec.ports),
              'ports, batch', len(o.targets), 'remaining parity dimension', E.n-len(o.U))
    for n in (3, 4, 8):
        r, _ = graph_instance(n, cycle(n))
        E, p, q = compile_record(r)
        assert len(q) == 4*n and not orbits(E, q).targets and eliminate(E, p, q) is None
        if n <= 4:
            assert len(check_small(r)) == 2**n+2*(-1)**n
    print('Undecorated cycles of 3, 4 and 8 vertices: both new tests abstain.')


def combined_examples(transport):
    old = transport.ordered_cycle(8)
    r = Record(old.order)
    result, witness, log = run(r, transport)
    assert result == 'repaired'
    assert witness <= set(r.order[:-1]) and sum(map(len, witness)) == len(r.ports)
    assert frozenset().union(*witness) == r.ports
    print('Ordered 8-cycle, combined:', result, 'cover', len(witness), 'batches', log_sizes(log))
    r = Record([{1, 2, 3}, {4, 5}, {6, 7}, {4}, {2, 6}, {3, 6}, {3}, {0, 1},
                {1, 4}, {7}, {0, 5, 7}, {2, 5}, {0}])
    result, _, log = run(r, transport)
    E = Energy(r)
    Y = [z for z in range(1 << E.n) if exact(E, z)]
    assert result == 'unknown' and not log
    assert len(Y) == 4 and all(0 < sum(E.x(i, z) for z in Y) < 4 for i in E.blocked)
    print('Different eight-port case: all nine blocked flags are optional, combined abstention.')


def audit(transport=None):
    from check_deletion import recordings, covers
    stats = Counter()
    links = {}
    for n in range(1, 6):
        for rec in recordings(n):
            cs = covers(rec)
            check_small(rec, cs, stats)
            E, packets, equations = compile_record(rec)
            how, ids = stage(E, packets, equations)
            if ids:
                gone = {E.lessons[i] for i in ids}
                assert gone and gone <= set(rec.blocked)
                assert not cs or any(not (a & gone) for a in cs)
                nxt = tuple(s for s in rec.order if s not in gone)
                links[rec.order] = (how, nxt, bool(cs))
            else:
                assert how != 'impossible' or not cs
                assert how != 'terminal' or E.lift(0) in cs
                links[rec.order] = (how, None, bool(cs))
        print('Through', n, 'ports', dict(stats), flush=True)
    assert (stats['references'], stats['conflicts'], stats['repairable_conflict']) == (38721, 37315, 27180)
    outcomes = Counter()
    for key in links:
        steps = 0
        while links[key][1] is not None:
            _, nxt, feasible = links[key]
            assert links[nxt][2] == feasible and len(nxt) < len(key)
            key = nxt
            steps += 1
        status, _, feasible = links[key]
        outcomes[status+' / '+('yes' if feasible else 'no')] += 1
        outcomes['batches'] += steps
    print('Complete paths over the same small references:', dict(outcomes))
    if transport is not None:
        for key, (how, nxt, yes) in list(links.items()):
            if how != 'unknown':
                continue
            rec = Record(key)
            chosen = transport.choose(rec)
            if chosen is not None:
                assert chosen in rec.blocked
                nxt = tuple(s for s in key if s != chosen)
                links[key] = ('transport', nxt, yes)
        outcomes = Counter()
        for key in links:
            steps = 0
            while links[key][1] is not None:
                _, nxt, feasible = links[key]
                assert links[nxt][2] == feasible and len(nxt) < len(key)
                key = nxt
                steps += 1
            status, _, feasible = links[key]
            outcomes[status+' / '+('yes' if feasible else 'no')] += 1
            outcomes['batches'] += steps
        print('Combined paths:', dict(outcomes))
        assert outcomes['terminal / yes'] == 27818 and outcomes['impossible / no'] == 10903


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run tests without -O')
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--all-records', action='store_true', help='Check all records through five ports')
    ap.add_argument('--large', action='store_true', help='Include the larger families')
    ap.add_argument('--transport', action='store_true', help='Use transport.py on abstention')
    args = ap.parse_args()
    test_eight()
    test_derivatives()
    test_families(args.large)
    previous = None
    if args.transport:
        import transport as previous
        combined_examples(previous)
    if args.all_records:
        audit(previous)
