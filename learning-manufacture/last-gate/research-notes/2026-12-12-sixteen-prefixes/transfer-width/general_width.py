"""Fixed supports on general rows, the cycle with pairs and bounded occurrences.

The signed mark must be true at the target. Row indices are zero-based.
"""
from itertools import product

from anchored import bad, lit, probe
from wildcard import copy_trees


def points(variables):
    variables = list(variables)
    for bits in product((0, 1), repeat=len(variables)):
        yield dict(zip(variables, bits))


def injective(k, x):
    """Return a globally defined output and its fixed supports on the cycle/pair family."""
    if k < 3 or not k % 2:
        raise ValueError("odd k >= 3 required")
    w = (k + 5) // 3
    v = [2 + j for j in range(k)]
    pairs = [(k + 2 + 2*j, k + 3 + 2*j) for j in range(k)]
    rows = [(1, v[i], v[(i+1) % k]) for i in range(k)]
    supports = [{(j - t) % k for t in range(w)} for j in range(2*k)]
    y = dict.fromkeys(range(1, 3*k+2), 0)
    y[1] = 1
    if x[1] == 0:
        i = min(bad(rows, x))
        slots = [b for t in range(w) for b in pairs[(i+t) % k]]
        slots += [v[(i+t) % k] for t in range(1, w)]
        data = [1, x[v[i]]] + [x[a] for a, _ in pairs]
        if len(data) > len(slots):
            raise ArithmeticError("insufficient free coordinates")
        y.update(zip(slots, data))
    return y, supports


def decode_injective(k, y):
    """Invert on exactly one cycle defect with every pair valid."""
    w = (k + 5) // 3
    v = [2 + j for j in range(k)]
    pairs = [(k + 2 + 2*j, k + 3 + 2*j) for j in range(k)]
    nz = {i for i, (a, b) in enumerate(pairs) if y[a] or y[b]}
    starts = [i for i in nz if all((j - i) % k < w for j in nz)]
    if len(starts) != 1:
        raise ValueError("no unique starting pair")
    i = starts[0]
    slots = [b for t in range(w) for b in pairs[(i+t) % k]]
    slots += [v[(i+t) % k] for t in range(1, w)]
    bits = [y[b] for b in slots[1:k+2]]
    x = {1: 0}
    for t in range(k):
        x[v[(i+1+t) % k]] = bits[0] ^ (t & 1)
    for (a, b), bit in zip(pairs, bits[1:]):
        x[a], x[b] = bit, 1 - bit
    return x


def _gauss(eqs, vs):
    """Affine forms for all unknowns, with a mask of free symbolic coordinates."""
    basis = {}
    for mask, b in eqs:
        while mask:
            i = mask.bit_length() - 1
            if i not in basis:
                basis[i] = mask, b
                break
            prev, rhs = basis[i]
            mask ^= prev
            b ^= rhs
        if not mask and b:
            raise ValueError("inconsistent relaxation")
    forms = {}
    for i, v in enumerate(vs):
        if i not in basis:
            forms[v] = 1 << i, 0
            continue
        mask, b = basis[i]
        mask ^= 1 << i
        result = 0
        while mask:
            t = mask & -mask
            a, c = forms[vs[t.bit_length()-1]]
            result ^= a
            b ^= c
            mask ^= t
        forms[v] = result, b
    return forms


def affine_closure(rows, mark=1):
    """Odd parity plus every forced consequence of a true constant literal."""
    vs = sorted({abs(l) for r in rows for l in r} | {abs(mark)})
    masks = {v: 1 << i for i, v in enumerate(vs)}
    eqs = [(sum(masks[abs(l)] for l in r), 1 ^ (sum(l < 0 for l in r) & 1))
           for r in rows]
    pins = {(masks[abs(mark)], 1 ^ int(mark < 0))}
    while True:
        forms = _gauss(eqs + sorted(pins), vs)
        old = len(pins)
        for row in rows:
            for l in row:
                if forms[abs(l)] == (0, 1 ^ int(l < 0)):
                    pins.update((masks[abs(t)], int(t < 0)) for t in row if t != l)
        if old == len(pins):
            return forms


def _four_prob(row, forms, free, seed):
    """Four times the conditional probability of (1,1,1), using binary rank."""
    basis = {}
    for l in row:
        mask, b = forms[abs(l)]
        b ^= (mask & seed).bit_count() & 1
        b ^= int(l < 0) ^ 1
        mask &= free
        while mask:
            i = mask.bit_length() - 1
            if i not in basis:
                basis[i] = mask, b
                break
            t, u = basis[i]
            mask ^= t
            b ^= u
        if not mask and b:
            return 0
    if len(basis) > 2:
        raise ArithmeticError("the parity equation was lost")
    return 4 >> len(basis)


def general_table(rows, mark=1):
    """Polynomial-time quarter bound. The supplied signed mark must be true at target."""
    n = len(rows)
    if not mark:
        raise ValueError("a nonzero signed mark is required")
    if n == 0 or any(len(r) != 3 or len(set(map(abs, r))) != 3 or 0 in r for r in rows):
        raise ValueError("nonempty list of signed triples with distinct variables required")
    forms = affine_closure(rows, mark)
    full = 0
    for a, _ in forms.values():
        full |= a
    h = 1
    while h*h*n.bit_length() < n:
        h += 1
    supports = [set() for _ in rows]
    table = []
    for i in range(n):
        weights = [(h+1)**len(s) * h**(i-len(s)) for s in supports]
        seed, free = 0, full
        while free:
            bit = free & -free
            free ^= bit
            def score(value):
                return sum(w*_four_prob(r, forms, free, value)
                           for w, r in zip(weights, rows))
            if score(seed | bit) < score(seed):
                seed |= bit
        y = {v: ((mask & seed).bit_count() & 1) ^ b for v, (mask, b) in forms.items()}
        for j in bad(rows, y):
            supports[j].add(i)
        table.append(y)
    return table, supports, h


def evaluate_general(rows, table, x):
    """Defined on every input. An empty defect set is unreachable on the bad side."""
    return dict(table[min(bad(rows, x), default=0)])


def bounded(inst):
    """Two complete trees per variable, opposite directions, common leaves."""
    translated, links, copies, depth = copy_trees(inst["rows"])
    return dict(base=inst, rows=translated+links, links=links, copies=copies, depth=depth)


def lift(limited, word, cut=None):
    """Lift consistently, or flip the mark through levels 0,...,cut-1."""
    m = limited["base"]["m"]
    y = {}
    for v, vs in limited["copies"].items():
        for a,t in vs:
            y[a] = int(t < cut) if v == m and cut is not None else word[v]
    for a,b,z in limited["links"]:
        y[z] = 0
    return y


def cut_word(limited, i):
    base = limited["base"]
    d = limited["depth"][base["m"]]
    return lift(limited, probe(base, i % base["k"]), 1 + i % d)


def ball_constructor(rows, mark=1):
    """Truncate when the ball would exceed max(1, floor(log2 N)) vertices.

    Use every radius through the last affordable one. This can only improve
    the radius count in the asymptotic bounded-occurrence argument.
    """
    n = len(rows)
    if not n:
        raise ValueError("use at least one row")
    limit = max(1, n.bit_length()-1)
    dist = {abs(mark):0}
    radii = 1
    for radius in range(1, n+1):
        more = {abs(l) for r in rows if any(abs(a) in dist for a in r)
                for l in r if abs(l) not in dist}
        if not more:
            radii = n+1
            break
        if len(more)+len(dist) > limit:
            break
        dist.update(dict.fromkeys(more,radius))
        radii += 1
    internal = [r for r in rows if all(abs(a) in dist for a in r)]
    fixed = next((p for p in points(dist) if lit(mark,p) and not bad(internal,p)), None)
    if fixed is None:
        raise ValueError("no local extension")
    supports = []
    for j,r in enumerate(rows):
        levels = [dist.get(abs(a),radii) for a in r]
        support = {j}
        if min(levels) < max(levels):
            support.update(range(min(levels),n,radii))
        supports.append(support)
    def run(x):
        radius = min(bad(rows,x),default=0) % radii
        return {**x, **{v:fixed[v] for v,t in dist.items() if t<=radius}}
    return run, supports, radii
