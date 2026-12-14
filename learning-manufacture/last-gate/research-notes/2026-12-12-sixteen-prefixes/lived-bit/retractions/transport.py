"""Transport unknown M2 covers by exchanges, one-way moves or conditional moves.

None means the search abstained. Only the finite tests enumerate covers.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations

from model import (
    Builder, Energy, GF, Record, add_all, bit, cycle, graph_instance, pair_tables, positions,
    product_chain, signed_sum,
)


@dataclass(frozen=True)
class Layer:
    direction: int
    terms: tuple


@dataclass(frozen=True)
class Proof:
    # Pair of indices among all surviving lessons, not local blocked indices.
    pair: tuple
    layers: tuple
    # Core translation v(z) = offset XOR sum_j e_j * dot(masks[j],z).
    offset: int
    masks: tuple

    def move(self, E, z):
        """For testing or replay only. Construction does not ask for z."""
        v = self.offset ^ sum(bit(a & z) << j for j, a in enumerate(self.masks))
        for layer in reversed(self.layers):
            if signed_sum(E.c, layer.terms, z ^ v) != signed_sum(E.c, layer.terms, z):
                v ^= layer.direction
        return z ^ v


def peel(c, protect):
    """Find a one- or four-term constant-magnitude difference, if one exists.
    For every term u, syn[u] records its column in a basis of row dependencies.
    A subset can be toggled in isolation iff its syndromes XOR to zero.
    The extra protected forms are required to stay fixed.
    """
    if not c:
        return None
    m = list(c)
    syn = [0]*len(m)
    basis = GF()
    row = 1
    for j, u in enumerate(m + list(protect)):
        tag = 1 << j if j < len(m) else 0
        a, b = basis.reduce(u, tag)
        if a:
            basis.append(a, b)
        elif b:
            for i in positions(b):
                syn[i] ^= row
            row <<= 1

    def finish(indices):
        rhs = sum(1 << i for i in indices)
        d = 0
        for p in sorted(basis.rows):
            a, b = basis.rows[p]
            d |= (bit(rhs & b) ^ bit(a & d)) << p
        return Layer(d, tuple(sorted(m[i] for i in indices)))

    for i, s in enumerate(syn):
        if not s:
            return finish((i,))
    # A parallelogram of equal absolute coefficients with negative product.
    # Matching pairs cannot share exactly one endpoint since u XOR v is fixed.
    index = {}
    groups = defaultdict(list)
    for i, u in enumerate(m):
        groups[abs(c[u])].append(i)
    for w, ids in groups.items():
        if len(ids) < 4:
            continue
        for i, j in combinations(ids, 2):
            u, v = m[i], m[j]
            negative = int(c[u]*c[v] < 0)
            key = (w, u ^ v, syn[i] ^ syn[j])
            match = index.get((key, 1-negative))
            if match is not None:
                return finish((i, j, *match))
            index[(key, negative)] = (i, j)
    return None


def signed_periods(f):
    """All (t,epsilon) such that f[s XOR t] = (-1)^epsilon f[s].
    f is a nonempty sparse map. The successful pairs form a binary subspace.
    """
    base = next(iter(f))
    out = GF()
    for u, a in f.items():
        if abs(a) != abs(f[base]):
            continue
        t = u ^ base
        sign = 1 if a == f[base] else -1
        if all(f.get(s ^ t, 0) == sign*b for s, b in f.items()):
            out.append((t << 1) | int(sign < 0))
    return out


def affine_swap(E, core, H, pair):
    """Exact synthesis for the specified observation subspace H.
    Unknowns are the affine translations of a basis of the quotient modes.
    These lie in their signed period spaces, often of dimension zero or one.
    """
    i, j = pair
    delta = E.forms[i] ^ E.forms[j]
    hspace = GF()
    for h in H:
        hspace.append(h)
    if hspace.full_reduce(delta >> 1):
        return None
    buckets = defaultdict(dict)
    for u, a in core.items():
        r = hspace.full_reduce(u)
        if r:
            buckets[r][u ^ r] = a
    target = hspace.full_reduce(E.forms[i] >> 1)
    if not target and delta:
        return None
    # The target, if absent from the spectrum, may have any shift in H + 1.
    periods = {r: signed_periods(f) for r, f in buckets.items()}
    coords, params, equations = GF(), [], GF()

    def register(r, options):
        q, tag = coords.reduce(r)
        if not q:
            return
        indices = 0
        for g in options:
            indices |= 1 << len(params)
            params.append(g)
        coords.append(q, tag ^ indices)

    if target:
        # Encode prescribed value by a single bit, then force it.
        register(target, [delta])
        equations.append(1, 1)
    for r, per in sorted(periods.items(), key=lambda item: len(item[1].rows)):
        register(r, [a for a, _ in per.rows.values()])
    # A dependent mode must receive an allowed signed period as well.
    for r, per in periods.items():
        a, tags = coords.reduce(r)
        assert not a
        checks = defaultdict(int)
        for tag in positions(tags):
            for p in positions(per.full_reduce(params[tag])):
                checks[p] ^= 1 << tag
        if any(not equations.append(row, 0) for row in checks.values()):
            return None
    assignment = equations.point()
    solver = GF()
    for a, _ in hspace.rows.values():
        solver.append(a, 0)
    for a, tags in coords.rows.values():
        val = add_all(params[t] for t in positions(tags & assignment))
        if not solver.append(a, val):
            return None
    result = [0]*E.n
    for p in sorted(solver.rows):
        a, b = solver.rows[p]
        result[p] = b ^ add_all(result[i] for i in positions(a ^ (1 << p)))
    shift = sum((x & 1) << i for i, x in enumerate(result))
    return shift, tuple(x >> 1 for x in result)


def observations(core, target):
    """Polynomial proposals from public coefficients only. These hypotheses
    affect discovery, never the independent verification of a certificate.
    """
    yield (target,) if target else ()
    high = {r for r, a in core.items() if abs(a) >= 2}
    low = {r for r, a in core.items() if abs(a) == 1}
    if not (high and low):
        return
    adj = {u: [] for u in high}
    for u, v in combinations(high, 2):
        if u ^ v in low:
            adj[u].append(v)
            adj[v].append(u)
    while adj:
        active = [next(iter(adj))]
        component = []
        while active:
            u = active.pop()
            if u in adj:
                component.append(u)
                active.extend(adj.pop(u))
        # Does this observation span contain the requested difference?
        g = GF()
        for u in component:
            g.append(u)
        if not g.reduce(target)[0]:
            yield tuple(component)


def verify(E, P):
    """Independent polynomial verification. Does not call the search, perform
    Gaussian synthesis, consult any repair, or trust the proposed groups."""
    if not E.consistent or P.pair not in E.pairs:
        return False
    if len(P.masks) != E.n or len(P.layers) > len(E.c):
        return False
    if any(v < 0 or v.bit_length() > E.n for v in (P.offset, *P.masks)):
        return False
    i, j = P.pair
    core = dict(E.c)
    for g in P.layers:
        d = g.direction
        if d <= 0 or d.bit_length() > E.n:
            return False
        if any(bit(d & (E.forms[k] >> 1)) for k in P.pair):
            return False
        touched = tuple(sorted(u for u in core if bit(d & u)))
        if touched != g.terms or not 1 <= len(touched) <= 4:
            return False
        # Square by exact integer convolution, no state enumeration.
        square = Counter()
        for a in touched:
            for b in touched:
                square[a ^ b] += core[a]*core[b]
        if not square[0] or any(value for u, value in square.items() if u):
            return False
        for u in touched:
            del core[u]

    def change(u):
        a = add_all(P.masks[k] for k in positions(u))
        return (a << 1) | bit(P.offset & u)

    # The translation is unchanged by itself and by all peeled directions.
    for a in set(P.masks):
        if change(a) or any(bit(a & g.direction) for g in P.layers):
            return False
    delta = E.forms[i] ^ E.forms[j]
    if any(change(E.forms[k] >> 1) != delta for k in P.pair):
        return False
    # Independently substitute the actual affine core map in its polynomial.
    image = Counter()
    for u, a in core.items():
        w = change(u)
        image[u ^ (w >> 1)] += -a if w & 1 else a
    return dict(image) == core


def find_certificate(record, pair=None):
    """Total polynomial search for a sufficient condition. None is abstention.
    pair is optional and contains two indices in record.order, not port IDs.
    """
    return search_energy(Energy(record), pair)


def search_energy(E, pair, allow_layers=True):
    if not E.consistent:
        return None
    pairs = E.pairs if pair is None else [tuple(sorted(pair))]
    for ij in pairs:
        if ij not in E.pairs:
            continue
        i, j = ij
        if E.forms[i] == E.forms[j]:
            continue  # identical flags prove exclusion by a different test
        protected = (E.forms[i] >> 1, E.forms[j] >> 1)
        core = dict(E.c)
        layers = []
        while True:
            for h in observations(core, protected[0] ^ protected[1]):
                move = affine_swap(E, core, h, ij)
                if move is None:
                    continue
                P = Proof(ij, tuple(layers), *move)
                if verify(E, P):
                    return P
            if not allow_layers:
                break
            step = peel(core, protected)
            if step is None:
                break
            layers.append(step)
            for u in step.terms:
                del core[u]
    return None


def selector(record):
    P = find_certificate(record)
    return None if P is None else record.order[P.pair[0]]



# A one-way extension. No equinumerosity is required of the two branches.
@dataclass(frozen=True)
class Drop:
    index: int
    layers: tuple
    final: int  # zero for linear exclusion

    def move(self, E, z):
        if not E.x(self.index, z):
            return z
        c, history = dict(E.c), []
        for g in self.layers:
            history.append(c)
            c = project(c, g.terms)
        z ^= self.final
        for g, old in zip(reversed(self.layers), reversed(history)):
            if signed_sum(old, g.terms, z) > 0:
                z ^= g.direction
        return z


def project(c, terms):
    """Minimize over one direction. Drop an irrelevant constant and rescale
    by a positive factor. The expression is an exact integer transform even
    when the signs in the tiny truth table are linearly dependent."""
    from math import gcd
    t = len(terms)
    assert 1 <= t <= 3
    out = Counter({u: a << t for u, a in c.items() if u not in terms})
    for pattern in range(1 << t):
        mag = abs(sum((-1 if pattern >> j & 1 else 1)*c[u] for j, u in enumerate(terms)))
        for i, j in combinations(range(t), 2):
            out[terms[i] ^ terms[j]] += (1 if bit(pattern & ((1 << i) | (1 << j))) else -1)*mag
    scale = gcd(*out.values()) or 1
    return {u: a//scale for u, a in out.items() if a}


def safe_sign(c, terms, flag):
    """The affected sum must be nonnegative on the slice where flag=1."""
    for pat in range(1 << len(terms)):
        value = sum((-1 if pat >> j & 1 else 1)*c[u] for j, u in enumerate(terms))
        if value < 0:
            s = GF()
            if s.append(flag >> 1, 1 ^ (flag & 1)) and all(
                    s.append(u, pat >> j & 1) for j, u in enumerate(terms)):
                return False
    return True


def verify_drop(E, p):
    if p.index not in E.blocked or not E.pairs:
        return False
    if not E.consistent:
        return not p.layers and not p.final
    f = E.forms[p.index]
    if not p.final:
        return not p.layers and not f
    if len(p.layers) > E.n or p.final < 0 or p.final.bit_length() > E.n:
        return False
    c = dict(E.c)
    for step in p.layers:
        d = step.direction
        if d <= 0 or d.bit_length() > E.n or bit((f >> 1) & d):
            return False
        moved = tuple(sorted(u for u in c if bit(u & d)))
        if moved != step.terms or not 1 <= len(moved) <= 3:
            return False
        c = project(c, moved)
    moved = tuple(u for u in c if bit(u & p.final))
    return (len(moved) <= 3 and bit((f >> 1) & p.final) == 1
            and safe_sign(c, moved, f))


def short_moves(c, flag):
    """All possible effects on the spectrum and the target with <=3 touched
    terms. Only one representative for each different effect is necessary."""
    m = list(c)
    basis = GF()
    syn = [0]*len(m)
    row = 1
    for i, u in enumerate(m):
        a, b = basis.reduce(u, 1 << i)
        if a:
            basis.append(a, b)
        else:
            for j in positions(b):
                syn[j] ^= row
            row <<= 1
    q, tag = basis.reduce(flag)
    if q:
        # The target can already be flipped without touching any term.
        basis.append(q, 1 << len(m))
        candidates = [()]
    else:
        def patterns():
            index = defaultdict(list)
            for i, s in enumerate(syn):
                index[s].append(i)
                if not s:
                    yield (i,)
            for ids in index.values():
                yield from combinations(ids, 2)
            for i, j in combinations(range(len(m)), 2):
                for k in index.get(syn[i] ^ syn[j], ()):
                    if k > j:
                        yield (i, j, k)
        candidates = patterns()
    for chosen in candidates:
        target = sum(1 << i for i in chosen) if chosen else 1 << len(m)
        d = 0
        for p in sorted(basis.rows):
            a, b = basis.rows[p]
            d |= (bit(d & a) ^ bit(target & b)) << p
        yield Layer(d, tuple(sorted(m[i] for i in chosen)))


def find_drop(record, index=None):
    """One-sided sufficient criterion. May abstain. A prescribed index is optional."""
    E = Energy(record)
    if not E.pairs:
        return None
    ids = sorted(E.blocked) if index is None else [index]
    for i in ids:
        if i not in E.blocked:
            raise ValueError('Expected a blocked index')
        if not E.consistent or not E.forms[i]:
            return Drop(i, (), 0)
        f = E.forms[i]
        if f == 1:
            continue
        layers, c = [], dict(E.c)
        while True:
            pending = None
            for g in short_moves(c, f >> 1):
                if bit((f >> 1) & g.direction):
                    if safe_sign(c, g.terms, f):
                        proof = Drop(i, tuple(layers), g.direction)
                        assert verify_drop(E, proof)
                        return proof
                elif pending is None:
                    pending = g
            if pending is None:
                break
            c = project(c, pending.terms)
            layers.append(pending)
    return None



# Restrict only a consequence of the hypothesis "b writes", *without*
# imposing b on the transformation itself.
def propagate(E, target):
    pending, known = [(target, 1)], {}
    while pending:
        i, v = pending.pop()
        if i in known:
            if known[i] != v:
                return None
            continue
        known[i] = v
        for p in E.lessons[i]:
            row = E.at[p]
            fixed = sum(known.get(k, 0) for k in row)
            rest = [k for k in row if k not in known]
            if fixed > 1 or (not fixed and not rest):
                return None
            if fixed:
                pending.extend((k, 0) for k in rest)
            elif len(rest) == 1:
                pending.append((rest[0], 1))
    return known


@dataclass(frozen=True)
class Slice:
    # Each entry is an affine form in the new coordinates, for an old bit.
    sub: tuple
    free: tuple

    def restrict(self, form):
        return (form & 1) ^ add_all(self.sub[i] for i in positions(form >> 1))

    def embed(self, t):
        return sum(((f & 1) ^ bit((f >> 1) & t)) << i for i, f in enumerate(self.sub))

    def read(self, z):
        return sum(((z >> i) & 1) << j for j, i in enumerate(self.free))


def restrict_energy(E, pins):
    sys2 = GF()
    for i, val in pins:
        f = E.forms[i]
        if not sys2.append(f >> 1, (f & 1) ^ val):
            return None
    sub, free = [], []
    for i in range(E.n):
        if i in sys2.rows:
            a, b = sys2.rows[i]
            sub.append(b ^ add_all(sub[j] for j in positions(a ^ (1 << i))))
        else:
            free.append(i)
            sub.append(1 << len(free))
    face = Slice(tuple(sub), tuple(free))
    R = object.__new__(Energy)
    R.at, R.lessons, R.blocked, R.pairs = E.at, E.lessons, E.blocked, E.pairs
    R.consistent, R.n = True, len(free)
    R.forms = [face.restrict(f) for f in E.forms]
    c = Counter()
    for u, w in E.c.items():
        g = face.restrict(u << 1)
        c[g >> 1] += -w if g & 1 else w
    R.constant = E.constant + c.pop(0, 0)
    R.c = {u: a for u, a in c.items() if a}
    return R, face


@dataclass(frozen=True)
class Conditional:
    index: int
    pins: tuple
    exchange: Proof

    def move(self, E, z):
        # z must be a true cover; the proof makes no claim away from the face.
        if not E.x(self.index, z):
            return z
        R, face = restrict_energy(E, self.pins)
        t = face.read(z)
        if face.embed(t) != z:
            raise ValueError('State is not on the certified face')
        return face.embed(self.exchange.move(R, t))


def verify_conditional(E, P):
    if not E.consistent or P.index not in P.exchange.pair:
        return False
    if P.exchange.pair not in E.pairs or len(P.pins) > len(E.forms):
        return False
    known = propagate(E, P.index)
    if known is None or any(i not in known or known[i] != v for i, v in P.pins):
        return False
    res = restrict_energy(E, P.pins)
    if res is None:
        return False
    R, face = res
    return R.forms[P.index] >= 2 and verify(R, P.exchange)


def find_conditional(record, pair=None):
    """First try implications on complementary pairs, then one forced flag
    at a time (including reference owners). Keep the target variable free.
    No SAT guess or witness supplied. Abstention on failure."""
    E = Energy(record)
    if not E.consistent:
        return None
    complements = [(i, j) for i, j in E.pairs if E.forms[i] ^ E.forms[j] == 1]
    pairs = ([tuple(sorted(pair))] if pair is not None else
             complements + [p for p in E.pairs if p not in complements])

    def try_context(ij, i, pins):
        if not pins:
            return None
        face = restrict_energy(E, pins)
        if not face or face[0].forms[i] < 2:
            return None
        proof = search_energy(face[0], ij, allow_layers=False)
        if proof is not None:
            result = Conditional(i, pins, proof)
            if verify_conditional(E, result):
                return result
        return None

    for single in (False, True):
        for ij in pairs:
            if ij not in E.pairs:
                continue
            for i in ij:
                known = propagate(E, i)
                if known is None:
                    continue
                candidates = sorted(known) if single else [a for a, _ in complements]
                pins = tuple((a, known[a]) for a in candidates if a in known
                             and (E.forms[a] >> 1) != (E.forms[i] >> 1)
                             and E.forms[a] >= 2)
                contexts = [(pin,) for pin in pins] if single else [pins]
                for context in contexts:
                    result = try_context(ij, i, context)
                    if result:
                        return result
    return None


def choose(record):
    """Try all three methods. Return a blocked support if certified, else None."""
    ans = selector(record)
    if ans is not None:
        return ans
    p = find_drop(record) or find_conditional(record)
    return None if p is None else record.order[p.index]


# Everything below this line makes examples or checks the results.
# No example information is supplied to the public search.
def check_exhaustive(E, proof):
    """Testing only. Check *all* parity assignments, including invalid covers."""
    assert verify(E, proof)
    covers = 0
    for z in range(1 << E.n):
        values = E.lifted(z)
        occupancy = [sum(values[j] for j in row) for row in E.at.values()]
        assert set(occupancy) <= {1, 3}
        assert E.value(z) == 4*occupancy.count(3)
        covers += 3 not in occupancy
        z1 = proof.move(E, z)
        assert E.value(z1) == E.value(z) and proof.move(E, z1) == z
        i, j = proof.pair
        assert E.x(i, z1) == E.x(j, z) and E.x(j, z1) == E.x(i, z)
    return covers


def run_cases(large=False):
    for k in (1, 2, 3, 5, 7, 12, 24) + ((48, 96) if large else ()):
        r, pair = product_chain(k, 157+k)
        E = Energy(r)
        proof = find_certificate(r, pair)
        assert E.n == 2*k+1 and len(E.c) == 4*k
        assert proof is not None and verify(E, proof)
        if k <= 5:
            assert check_exhaustive(E, proof) == 2**(k+1)
        if k >= 2:
            assert len(proof.layers) >= k-1
        print('Product chain', k, 'ports', len(r.ports), 'free', E.n,
              'layers', len(proof.layers), 'verified')
    for n, k in [(3, 0), (4, 0), (8, 0), (8, 4), (32, 0)] + (
            [(64, 8), (128, 0)] if large else []):
        r, pair = graph_instance(n, cycle(n), k, 19*n+k)
        E = Energy(r)
        proof = find_certificate(r, pair)
        assert proof is not None and verify(E, proof)
        if n <= 4:
            assert check_exhaustive(E, proof) == 2**n + 2*(-1)**n
        print('Cycle', n, 'chain', k, 'ports', len(r.ports), 'free', E.n,
              'layers', len(proof.layers), 'verified')
    r, pair = graph_instance(4, list(combinations(range(4), 2)), 2, 789)
    E = Energy(r)
    p = find_certificate(r)
    assert p is not None and check_exhaustive(E, p) == 0
    print('K4 plus chain: unmarked certificate verified, zero covers as expected')


def ordered_cycle(n):
    """Same incidence and order as ordered_cycle(n) in the earlier m2_iteration."""
    r, _ = graph_instance(n, [(i, i+1) for i in range(n-1)]+[(0, n-1)])
    front = [r.writers[8*v+i] for v in range(n) for i in (2, 7)]
    old = set(front)
    return Record(front+[s for s in r.order if s not in old])


def one_component(a, b):
    """Test whether all lessons in the symmetric difference are connected."""
    rest = set(a ^ b)
    if not rest:
        raise ValueError("Distinct repairs required")
    reached = set(rest.pop())
    while True:
        touch = {s for s in rest if s & reached}
        if not touch:
            return not rest
        rest -= touch
        for s in touch:
            reached.update(s)


def difference_test(cs):
    pairs = list(combinations(cs, 2))
    unique = len({a ^ b for a, b in pairs}) == len(pairs)
    connected = all(one_component(a, b) for a, b in pairs)
    assert unique == connected
    return unique


def test_differences():
    for k in (3, 4):
        r, _ = pair_tables(k, 37+k)
        E = Energy(r)
        assert E.n == k + k*(k-1)//2
        ys = [z for z in range(1 << E.n) if not E.value(z)]
        assert len(ys) == 1 << k
        assert min(sum(E.x(i, z) for z in ys) for i in E.blocked) == 1 << (k-2)
        assert len({a ^ b for a, b in combinations(ys, 2)}) == len(ys)*(len(ys)-1)//2
        print('Pair tables:', k, 'bits,', len(ys), 'repairs, all differences distinct')

    # A hand-checkable finite obstacle. No single constant correction for
    # ANY blocked lesson, even if its number of affected terms is unbounded.
    r = Record([{1, 2}, {3, 4, 5}, {6}, {7, 8}, {5}, {0, 6}, {1, 4}, {3, 5},
                {2, 3}, {8}, {6, 7}, {4, 7}, {0, 2, 8}, {1}, {0}])
    E = Energy(r)
    ys = [z for z in range(1 << E.n) if not E.value(z)]
    uses = [sum(E.x(i, z) for z in ys) for i in range(4, 14)]
    assert ys == [0, 1, 2, 4, 11, 16, 24] and uses == [2, 4, 2, 3, 2, 2, 2, 3, 3, 3]
    assert len({a ^ b for a, b in combinations(ys, 2)}) == 21
    assert all(uses[i-4] != uses[j-4] for i, j in E.pairs)
    cs = {frozenset(s for i, s in enumerate(E.lessons) if E.x(i, z)) for z in ys}
    assert difference_test(cs)
    assert find_certificate(r) is None and find_drop(r) is None
    for target in (None, (10, 11)):
        p = find_conditional(r, target)
        assert p is not None and verify_conditional(E, p)
        assert all(not E.value(p.move(E, z)) and not E.x(p.index, p.move(E, z)) for z in ys)
        if target is not None:
            assert p.index == 10 and p.pins == ((2, 0),)
            assert (p.exchange.offset, p.exchange.masks) == (1, (14, 10, 0, 10))
            restricted, _ = restrict_energy(E, p.pins)
            assert check_exhaustive(restricted, p.exchange) == 6
        print('Nine ports: 7 repairs, 21 differences. Certificate:', p)
    # Any fixed translation fails, even just on the genuine covers.
    assert not any(bit((E.forms[i] >> 1) & d) and all(z ^ d in ys for z in ys if E.x(i, z))
                   for d in range(1, 1 << E.n) for i in E.blocked)


def audit():
    from check_deletion import recordings, covers
    cnt = Counter()
    for n in range(1, 6):
        for rec in recordings(n):
            cnt['recordings'] += 1
            cs = covers(rec)
            difference_test(cs)
            if not rec.conflict():
                continue
            cnt['conflicts'] += 1
            cnt['repairable'] += bool(cs)
            E = Energy(rec)
            p, q = find_certificate(rec), find_drop(rec)
            cnt['exchange'] += p is not None
            cnt['one_way'] += q is not None
            cnt['either'] += p is not None or q is not None
            cnt['either_repairable'] += bool(cs) and (p is not None or q is not None)
            if p is not None:
                assert check_exhaustive(E, p) == len(cs)
                cnt['exchange_states'] += 1 << E.n
                for i in p.pair:
                    assert not cs or any(rec.order[i] not in c for c in cs)
            if q is not None:
                assert verify_drop(E, q)
                assert not cs or any(rec.order[q.index] not in c for c in cs)
                if q.final:
                    for z in range(1 << E.n):
                        y = q.move(E, z)
                        assert not E.x(q.index, y)
                        assert E.value(y) <= E.value(z)
                    cnt['one_way_states'] += 1 << E.n
            if p is None and q is None and cs and not cnt['first_miss']:
                cnt['first_miss'] += 1
                print('First nonempty abstention:', [sorted(s) for s in rec.order])
        print('Cumulative through', n, 'ports:', dict(cnt), flush=True)
    assert cnt['recordings'] == 38721 and cnt['conflicts'] == 37315
    assert (cnt['exchange'], cnt['one_way'], cnt['either']) == (11651, 36377, 36413)
    assert cnt['either_repairable'] == cnt['repairable'] == 27180


def dense(k, shuffle=None):
    """Complete bipartite graph. k full lists on both sides, plus one 01 list
    on the left and two 12 lists on the right. First gate marks the 01 pair."""
    t = Builder()
    left = [(0, 1)] + [(0, 1, 2)]*k
    right = [(1, 2)]*2 + [(0, 1, 2)]*k
    for v, colours in enumerate(left + right):
        if len(colours) == 2:
            t.plus((v, colours[0]), (v, colours[1]), t.one)
        else:
            t.plus((v, 0), (v, 1), ('partial', v))
            t.plus(('partial', v), (v, 2), t.one)
    for i, l in enumerate(left):
        for j, r in enumerate(right, len(left)):
            for a in sorted(set(l) & set(r)):
                t.plus((i, a), (j, a), ('edge', i, j, a))
    return t.wire(shuffle)


def test_dense(large):
    for k in (1, 2, 3, 5) + ((10, 16) if large else ()):
        r, pair = dense(k, 123+k)
        E = Energy(r)
        proof = find_conditional(r)  # includes the selection of the pair
        assert proof is not None and verify_conditional(E, proof)
        assert E.n == 4*k+3
        assert len(proof.pins) >= 1
        if k <= 2:
            uses = Counter()
            solutions = 0
            for z in range(1 << E.n):
                if E.value(z):
                    continue
                x = E.lifted(z)
                assert all(sum(x[i] for i in row) == 1 for row in E.at.values())
                uses.update(i for i, v in enumerate(x) if v)
                solutions += 1
                y = proof.move(E, z)
                assert E.value(y) == 0 and not E.x(proof.index, y)
            assert solutions == 8*(1 << k)-3
            assert all(uses[i] != uses[j] for i, j in E.pairs)
            assert min(sum(bit(d & u) for u in E.c) for d in range(1, 1 << E.n)) >= k+1
        print('Bipartite k', k, 'ports', len(r.ports), 'free', E.n,
              'forced context', len(proof.pins), 'unmarked one-way verified')


def test_limit():
    r = Record([{1, 2}, {3}, {4, 5}, {6}, {0, 2, 6}, {0, 3},
                {5}, {1, 3}, {1, 4}, {2, 5}, {4, 6}, {0}])
    E = Energy(r)
    solutions = [z for z in range(1 << E.n) if not E.value(z)]
    uses = [sum(E.x(i, z) for z in solutions) for i in range(len(E.forms))]
    assert len(solutions) == 5 and all(0 < a < 5 for a in uses)
    assert all(uses[i] != uses[j] for i, j in E.pairs)
    assert min(sum(bit(u & d) for u in E.c) for d in range(1, 1 << E.n)) == 4
    assert find_certificate(r) is None and find_drop(r) is None
    p = find_conditional(r)
    assert p is not None and verify_conditional(E, p)
    assert all(not E.value(p.move(E, z)) and not E.x(p.index, p.move(E, z)) for z in solutions)
    print('Seven ports:', len(solutions), 'covers, conditional transfer verified')
    print('Blocked counts', uses[4:])
    # Outside the bounded search. Exhaustively diagnose the minimum
    # number of terms in a direct monotone translation on this small case.
    good = []
    for d in range(1, 1 << E.n):
        for i in E.blocked:
            if bit((E.forms[i] >> 1) & d) and all(
                    E.value(z ^ d) <= E.value(z) for z in range(1 << E.n) if E.x(i, z)):
                good.append((sum(bit(u & d) for u in E.c), i, d))
    assert min(good) == (5, 9, 10)
    print('Seven-port diagnosis outside the search: minimum terms, index, shift', min(good))


def test_abstention():
    r = Record([{1, 2}, {3, 4}, {5, 6}, {7}, {1, 4}, {0, 2, 3}, {6}, {4, 6},
                {1, 5}, {3, 5}, {2}, {0, 7}, {0}])
    E = Energy(r)
    ys = [z for z in range(1 << E.n) if not E.value(z)]
    uses = [sum(E.x(i, z) for z in ys) for i in sorted(E.blocked)]
    assert len(ys) == 6 and uses == [2, 2, 2, 2, 2, 2, 2, 4]
    assert choose(r) is None
    print('Eight ports: six repairs, all blocked lessons removable, three abstentions')


def additional_tests():
    r = ordered_cycle(8)
    E = Energy(r)
    p = find_certificate(r)
    assert p is not None and verify(E, p)
    print('Ordered 8-cycle: unmarked pair (zero-based indices)', p.pair, 'verified')
    r = Record([{1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {1, 3}, {3, 4}, {0}])
    E = Energy(r)
    assert find_certificate(r) is None
    d = find_drop(r, 6)
    assert d is not None and verify_drop(E, d)
    for z in range(1 << E.n):
        y = d.move(E, z)
        assert not E.x(6, y) and E.value(y) <= E.value(z)
    print('Five-port imbalance: one-way check passed')
    # The affine search and the short one-way search are incomparable.
    r = Record([{1}, {2}, {3, 4}, {3}, {0, 1}, {1, 4}, {2, 4}, {0, 2, 3}, {0}])
    E = Energy(r)
    p = find_certificate(r)
    assert p is not None and check_exhaustive(E, p) == 3 and find_drop(r) is None
    print('Three-bit spectrum: exchange succeeds, short projection abstains')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run tests without -O')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--all-records', action='store_true', help='Check all records through five ports')
    parser.add_argument('--large', action='store_true', help='Add larger polynomial tests')
    args = parser.parse_args()
    run_cases(args.large)
    additional_tests()
    test_limit()
    test_differences()
    test_abstention()
    test_dense(args.large)
    if args.all_records:
        audit()
