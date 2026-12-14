"""Pointwise repair retractions and the one-call reduction from 3-colouring.

The graph and its labels build the instance. decode_answer needs only the public
coordinates, supplied default repair and index of a promised affine target.
"""
from dataclasses import dataclass
from random import Random

import model as kr


def fixed_mask(z, f, delta):
    """The affine map z -> z + f(z) delta. The low bit of f is its constant."""
    return z ^ (delta if kr.val(f, z) else 0)


def reset(z, f, w):
    """The degree-at-most-two reset to a good witness w."""
    return w if kr.val(f, z) else z


def reset_polynomials(n, f, w):
    x = kr.form(f)
    for i in range(n):
        var = kr.form(2 << i)
        dest = kr.ONE if w >> i & 1 else kr.ZERO
        yield var ^ kr.mul(x, var ^ dest)


def point_of(E, constraints):
    system = kr.GF()
    for i, b in constraints:
        f = E.forms[i]
        if not system.append(f >> 1, (f & 1) ^ b):
            raise ValueError('Incompatible parity values')
    if len(system.rows) != E.n:
        raise ValueError('Incomplete coordinate system')
    return system.point()


def decode_answer(E, z0, i):
    """One-bit reduction. Correct for ANY promised affine target on a guarded graph."""
    if i not in E.blocked:
        raise ValueError('Not a blocked lesson')
    return bool(E.x(i, z0))


def conflict_reset(E, z0):
    """Universal construction from an already known repair. Degree <= 2."""
    if not kr.exact(E, z0) or not E.pairs:
        raise ValueError('Expected a repair and a conflict')
    i = next(i for i in E.pairs[0] if not E.x(i, z0))
    return i, tuple(reset_polynomials(E.n, E.forms[i], z0))


@dataclass
class Instance:
    r: int
    edges: tuple
    guarded: bool
    record: object
    E: object
    index: dict
    names: dict
    default: object

    def colour(self, z):
        if self.guarded and self.E.x(self.index['d'], z):
            return None
        return tuple(next(c for c in range(3) if self.E.x(self.index[i, c], z))
                     for i in range(self.r))

    def point(self, colours):
        fixed = [(self.index[i, c], int(colours[i] == c))
                 for i in range(self.r) for c in (0, 1)]
        if self.guarded:
            fixed.append((self.index['d'], 0))
        return point_of(self.E, fixed)


def gates(r, edges, guarded):
    """Build ordinary or guarded colour constraints for the positive-copy compiler."""
    edges = tuple(sorted(tuple(sorted(e)) for e in edges))
    if (r < 2 or not all(0 <= i < j < r for i, j in edges)
            or len(edges) != len(set(edges))
            or set().union(*map(set, edges)) != set(range(r))):
        raise ValueError('A simple graph without isolated vertices is required')
    b = kr.Builder()
    for i in range(r):
        if guarded:
            for c in range(3):
                b.plus('d', (i, c), ('u', i, c))
            b.plus(('u', i, 0), (i, 1), ('partial', i))
        else:
            b.plus((i, 0), (i, 1), ('partial', i))
        b.plus(('partial', i), (i, 2), b.one)
    for i, j in edges:
        for c in range(3):
            b.plus(('u', i, c) if guarded else (i, c), (j, c), ('edge', i, j, c))
    return edges, b


def build(r, edges, guarded=True, seed=37):
    edges, b = gates(r, edges, guarded)
    initial, labels, _ = b.labelled()
    rng = Random(seed)
    perm = list(range(len(initial.ports)))
    rng.shuffle(perm)

    def shuffle_support(s):
        return frozenset(perm[j] for j in s)

    name_for = {shuffle_support(s): v for s, v in labels.items()}
    writers = [shuffle_support(s) for s in initial.writers[:-1]]
    blocked = list(name_for)
    rng.shuffle(writers)
    rng.shuffle(blocked)
    rec = kr.Record(writers + blocked + [shuffle_support(initial.last)])
    E = kr.Energy(rec)
    assert E.consistent and E.n == 2*r + int(guarded)
    assert len(rec.ports) == (1+56*r if guarded else 3+20*r) + 36*len(edges)
    index, names = {}, {}
    for i in sorted(E.blocked):
        name = name_for[E.lessons[i]]
        names[i] = name
        j = index.setdefault(name, i)
        assert E.forms[j] == E.forms[i]
    # Prefer actual conflict copies as designated examples.
    for pair in E.pairs:
        for i in pair:
            index[names[i]] = i
    default = None
    if guarded:
        fixed = [(index['d'], 1)]
        fixed.extend((index[i, c], 0) for i in range(r) for c in (0, 1))
        default = point_of(E, fixed)
        assert kr.exact(E, default)
        assert all(E.x(i, default) == (not (isinstance(v, tuple)
                                             and isinstance(v[0], int)))
                   for i, v in names.items())
    return Instance(r, edges, guarded, rec, E, index, names, default)


def switch_mask(I):
    """A public affine projection for a colour absent from the default.
    Toggling two colour indicators at vertex 0 preserves parity."""
    i = I.index[0, 0]
    n = I.E.n
    fixed = [(I.index[a, c], int(a == 0)) for a in range(I.r) for c in (0, 1)]
    other = point_of(I.E, [(I.index['d'], 1)] + fixed)
    d = other ^ I.default
    assert 0 < d < 1 << n and kr.bit((I.E.forms[i] >> 1) & d)
    return i, d


def conditional_swap(I):
    """No witness input. Use the known colour labels in the ordinary graph encoding.
    The transposition of colours 0 and 1 is affine, even in a shuffled parity basis.
    Restrict it to the solutions that use the selected flag by the degree-two formula."""
    if I.guarded:
        raise ValueError('This test uses the ordinary graph encoding')
    E = I.E
    j = I.index[0, 0]

    def swap(z):
        return point_of(E, [(I.index[i, c], E.x(I.index[i, c ^ 1], z))
                            for i in range(I.r) for c in (0, 1)])

    offset = swap(0)
    cols = [swap(1 << k) ^ offset for k in range(E.n)]
    tests = []
    for i in range(E.n):
        f = ((offset >> i) & 1) | sum(2 << k for k, col in enumerate(cols) if col >> i & 1)
        x = kr.form(2 << i)
        tests.append(x ^ kr.mul(kr.form(E.forms[j]), x ^ kr.form(f)))
    return j, tests
