#!/usr/bin/env python3
"""Finite checks for When the sign matters. Only the standard library is needed."""

from fractions import Fraction as F
from itertools import combinations, product
from math import atanh, exp, log, tanh


def powerset(points):
    for k in range(len(points) + 1):
        for subset in combinations(points, k):
            yield frozenset(subset)


def cut(edges, subset):
    return sum((u in subset) != (v in subset) for u, v in edges)


def four_vertices():
    edges = [(0, i) for i in range(1, 4)]
    for signed in (False, True):
        y = [-1, 1, 1, 1] if signed else [0] + [F(1, 2)] * 3
        x = ({(0, 1, 2): 1, (3,): 1} if signed else
             {tuple(j for j in range(4) if j != i): F(1, 2) for i in range(1, 4)})
        for v in range(4):
            load = sum(w for a, w in x.items() if v in a)
            assert load >= 1 and (not signed or load == 1)
        for a in powerset(range(4)):
            if len(a) <= 3:
                assert sum(y[i] for i in a) <= cut(edges, a)
        price = sum(w * cut(edges, a) for a, w in x.items())
        assert price == sum(y)
        assert F(price, 8) == (F(1, 4) if signed else F(3, 16))
    print("Three-leaf star at cutoff 3    F = 3/16    P = 1/4")


def incidence():
    # A cone on the complete graph on four vertices. Every chamber
    # has a private facet, which proves independence over any field.
    triangles = [frozenset((0, i, j)) for i, j in combinations(range(1, 5), 2)]
    facets = sorted({frozenset(e) for t in triangles for e in combinations(t, 2)},
                    key=lambda e: sorted(e))
    sites = facets + triangles
    edges = [(i, len(facets) + j) for i, e in enumerate(facets)
             for j, t in enumerate(triangles) if e < t]
    stars = [{i for i, a in enumerate(sites) if v in a} for v in range(5)]
    assert sum(cut(edges, a) for a in stars) == len(edges)
    for i, site in enumerate(sites):
        assert sum(i in a for a in stars) == len(site)
    y = [sum(i in e for e in edges) - 2 for i in range(len(facets))] + [-1] * 6
    count = 0
    for a in powerset(range(len(sites))):
        e = sum(i < len(facets) for i in a)
        internal = sum(i in a and j in a for i, j in edges)
        assert internal <= e + 2 * (len(a) - e)
        assert sum(y[i] for i in a) <= cut(edges, a)
        count += 1
    # Negative control. The full 2-skeleton on six vertices violates
    # the proposed incidence inequality on its entire vertex set.
    total = sum(1 for _ in combinations(range(6), 3))
    pairs = sum(1 for _ in combinations(range(6), 2))
    assert 3 * total > pairs + 2 * total
    print(f"Cone incidence subsets         {count}    dependent control rejected")


def projective_link():
    q = 13
    # Normalize the first nonzero coordinate in the projective plane.
    points = [(1, i, j) for i in range(q) for j in range(q)]
    points += [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    lines = [{i for i, p in enumerate(points)
              if sum(x * y for x, y in zip(p, v)) % q == 0} for v in points]
    assert len(lines) == len(points) == 183
    assert all(len(line) == q + 1 for line in lines)
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    flags = sum(map(len, lines))
    assert flags == 2562 and flags + len(points) + len(lines) == 2928
    print(f"Plane of order 13              {len(points)} points    {flags} flags    star size 2928")


def gadget_edges(s):
    # Position (i, i) is the terminal of cycle i.
    ring_edges = [(i*s+j, i*s+(j+1) % s) for i in range(s) for j in range(s)]
    links = [(i*s+j, j*s+i) for i, j in combinations(range(s), 2)]
    edges = ring_edges + links
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    for v in range(s*s):
        assert sum(v in e for e in edges) == (2 if v % (s+1) == 0 else 3)
    return edges


def cubic():
    checked = 0
    for s in (3, 4):
        edges = gadget_edges(s)
        terminals = [i*(s+1) for i in range(s)]
        for a in powerset(range(s*s)):
            t = sum(v in a for v in terminals)
            assert cut(edges, a) >= 2 * min(t, s-t)
            checked += 1
    counts = 0
    for s in range(3, 65):
        for x in range(s+1):
            for y in range(s-x+1):
                for p in range(s-x-y+1):
                    q = s-x-y-p
                    assert 2*(p+q) + x*y >= 2 * min(x+p, y+q)
                    counts += 1
    print(f"Cubic replacements             {checked} cuts    {counts} cycle-count cases")


def costs():
    for r, d in ((2, 14), (3, 32), (10, 1025), (100, 65537)):
        # Take a = r+1 facets and b = d chambers as counting units.
        a, b = r+1, d
        n = a+b
        rho = F(n, a*d*d + b*(r+1)**2)
        upper = F(a*d, 2*r*n)
        lower = F((d-2)*a - (r-1)*b, 2*n)
        assert lower == F(d-r-1, d+r+1)
        ratio = (rho*lower) / (rho*upper)
        assert ratio == F(2*r, r+1) * (1-F(r+1, d))
        assert 1 < ratio < 2
        if r == 2:
            assert (lower, upper) == (F(11, 17), F(21, 34))
        print(f"r = {r:3d}    d = {d:5d}           L/U = {float(ratio):.6f}")


def repair():
    # Test the two contractions of Lemma 4 and Proposition 5 together.
    vectors = list(product(range(9), repeat=2))

    def norm(a, b):
        return sum(abs(x-y) for x, y in zip(a, b))

    def transform(v, alpha):
        m = sum(v)
        s = 1-alpha*max(1, m) if 2*alpha*m <= 1 else 1/(4*alpha*m)
        u = max(0, 1-1/(alpha*m)) if m else 0
        assert (1-alpha)*min(1, m) <= s*m <= 1/(4*alpha)
        return tuple(s*x for x in v), tuple(u*x for x in v)

    checked = 0
    for alpha in (F(1, 2), F(1, 3), F(1, 5), F(1, 8)):
        images = {v: transform(v, alpha) for v in vectors}
        for v, w in combinations(vectors, 2):
            t, u = images[v]
            a, b = images[w]
            assert 2*norm(t, a) + norm(u, b) <= 2*norm(v, w)
            checked += 1
    print(f"Radial maps                    {checked} exact pair comparisons")


def gibbs_box():
    # Sites 6 and 7 are pinned plus. The trace {0, 2} can be connected
    # through neutral sites even when site 1 is plus.
    sites = set(range(6))
    inside = {0, 1, 2}
    kept = [(0, 1), (1, 2), (0, 6), (1, 6), (2, 6)]
    other = [(0, 3), (3, 4), (4, 2), (1, 5), (5, 4), (5, 7)]
    edges = kept + other
    checked = 0
    for field in product(range(-1, 2), repeat=3):
        def f(a):
            return sum(field[i] for i in a & inside) - cut(edges, a)

        sets = list(powerset(sites))
        values = {a: f(a) for a in sets}
        # beta = log(2), so exp(2 beta) = 4. Clear a common denominator.
        shift = -min(values.values())
        weights = {a: 4**(shift + f(a)) for a in sets}
        z = sum(weights.values())
        p = [sum(w for a, w in weights.items() if i in a) for i in range(8)]
        mean = sum(w*f(a) for a, w in weights.items())
        coarea = sum(field[i]*p[i] for i in inside) - sum(abs(p[i]-p[j]) for i, j in edges)
        top = max(values.values())
        positive = max([p[i] for i in inside if field[i] > 0] + [0])
        assert mean <= coarea <= positive*top
        assert mean >= (top - F(len(sites), 2))*z
        checked += len(sets)
    print(f"Gibbs box                      {checked} field and spin pairs")

    flips = joined = 0
    for a in powerset(sites):
        def same(edge):
            i, j = edge
            return (i in a) == (j in a)

        equal = [e for e in other if same(e)]
        weight = 0
        for opened in powerset(equal):
            weight += 3**len(opened)
            if 0 not in a:
                continue
            # A minus component formed using kept bonds and open edges
            # contains exactly the blocks to flip, including their neutrals.
            group = {0}
            while True:
                larger = set(group)
                for u, v in kept + list(opened):
                    if u in a and v in a and (u in group or v in group):
                        larger.update((u, v))
                if larger == group:
                    break
                group = larger
            trace = group & inside
            target = a - group
            assert all((i in target) == (j in target) for i, j in opened)
            assert cut(kept, a) - cut(kept, target) == cut(kept, trace)
            # Recover the flipped blocks from their trace and the open edges.
            restore = set(trace)
            for _ in range(len(sites)):
                for i, j in opened:
                    if i in restore or j in restore:
                        restore.update((i, j))
            assert target | restore == a and not (target & restore)
            flips += 1
            joined += trace == {0, 2}
        assert weight == 4**len(equal)
    assert joined > 0
    print(f"Conditioned flips              {flips} inversions    {joined} disconnected traces")


def tree():
    # Exact tree recursion in floating point. Each neutral stretch of L
    # bonds transmits a cavity magnetization by a factor tanh(beta)**L.
    n_outer, arms = 25, 100
    n_centre = 88*n_outer
    length = 1250*n_outer
    beta = log(10000*n_outer) / 2
    field = 1/(4*n_outer)  # dimensionless beta h
    bond = tanh(beta)
    stretch = bond**length

    def send(x, factor=bond):
        return atanh(factor*tanh(x))

    def incoming(fields):
        out = [0.]
        for value in fields[:-1]:
            out.append(send(value + out[-1]))
        return out

    outer = [-field]*n_outer
    right = incoming(outer[::-1])[::-1]
    message = send(outer[0] + right[0], stretch)
    attachments = list(range(0, n_centre, n_centre//arms))
    assert len(attachments) == arms
    centre = [field]*n_centre
    for i in attachments:
        centre[i] += message
    fwd = incoming(centre)
    rev = incoming(centre[::-1])[::-1]
    probabilities = []
    for i in attachments:
        left = send(field + fwd[i] + rev[i], stretch)
        for j in range(n_outer):
            probabilities.append((1+tanh(left+outer[j]+right[j]))/2)
            left = send(left+outer[j])
    size = n_centre + arms*(n_outer + length - 1)
    assert size == 3129600
    assert min(probabilities) > .75
    assert F(arms*n_outer-n_centre, size) > F(12, 125188)
    print(f"Tree recursion                 {size} sites    minimum plus = {min(probabilities):.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    four_vertices()
    incidence()
    projective_link()
    cubic()
    costs()
    repair()
    gibbs_box()
    tree()

