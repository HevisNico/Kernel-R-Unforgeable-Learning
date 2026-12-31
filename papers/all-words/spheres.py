#!/usr/bin/env python3
"""Check the charged flow lift on two triangulated cube surfaces.

Run with Python 3.10+ and constants.py in this directory. The two surfaces
share a source assignment. Their changes of frame are independent. These
checks cover the lifted vertex products and inverse pairs. Constant packets
and arbitrary partially active systems have separate checks.
"""

from collections import Counter
from itertools import product
from random import Random

from constants import G, check, cycles, inv, mul, one, triple


def mesh(L):
    """Return all 12 L^2 outward oriented triangles as integer corner triples."""
    check(L >= 1, "positive mesh size")
    triangles = []
    for axis in range(3):
        for side in (0, L):
            def point(i, j):
                xyz = [0, 0, 0]
                xyz[axis] = side
                xyz[(axis+1) % 3] = i
                xyz[(axis+2) % 3] = j
                return tuple(xyz)

            for i, j in product(range(L), repeat=2):
                a, b = point(i, j), point(i+1, j)
                c, d = point(i+1, j+1), point(i, j+1)
                if side == L:
                    triangles.extend(((a, b, c), (a, c, d)))
                else:
                    triangles.extend(((a, c, b), (a, d, c)))
    return tuple(triangles)


def factorizations(p):
    elements = [d for d in G if d != one and
                (mul[d][d] == one if p == 2 else triple(d, d, d) == one)]
    pairs = {}
    for d, e in product(elements, repeat=2):
        pairs.setdefault(mul[d][e], (d, e))
    check(set(pairs) == set(G), ("missing target", p))
    print(f"Order {p}. Factors {len(elements)}, products cover all 59 nonidentity targets.")
    return pairs


def path(readings, d1, d2):
    """Check all spine equations L_i R_i g_i = b^(i=1) and opposite readings."""
    b = cycles[0]
    L = d1
    reverse = forward = one
    for i, g in enumerate(readings):
        target = b if i == 0 else one
        R = triple(inv[L], target, inv[g])
        check(triple(L, R, g) == target, "spine equation")
        L = inv[R]
        reverse, forward = mul[g][reverse], mul[forward][g]
    check(R == d2 and mul[d1][d2] == mul[b][inv[reverse]], "bridge factors")
    check((reverse == b) == (mul[d1][d2] == one), "path target")
    return forward != reverse


class Surface:
    def __init__(self, L):
        triangles = mesh(L)
        self.n = len(triangles)
        self.anchor = triangles[0][0]
        self.vertices = sorted({x for t in triangles for x in t})
        self.arcs = []
        self.rows = []
        seen = {}
        for v, triangle in enumerate(triangles):
            row = []
            for x, y in zip(triangle, triangle[1:]+triangle[:1]):
                check(x != y and (x, y) not in seen, "surface orientation")
                if (y, x) in seen:
                    i = seen[y, x][0]
                    s = -1
                else:
                    i, s = len(self.arcs), 1
                    self.arcs.append((x, y))
                seen[x, y] = (i, v)
                row.append((i, s))
            self.rows.append(row)
        check(self.n == 12*L*L and len(self.vertices) == 6*L*L+2, "surface counts")
        check(len(seen) == 2*len(self.arcs) == 36*L*L, "opposite sides")
        check(self.arcs[0][0] == self.anchor, "subdivision anchor")
        degrees = Counter(x for arc in self.arcs for x in arc)
        check(max(degrees.values()) <= 8, "corner degree")
        self.ends = [(seen[x, y][1], seen[y, x][1]) for x, y in self.arcs]
        check(len(set(map(frozenset, self.ends))) == len(self.arcs), "simple dual")
        self.parent = {0: None}
        queue = [0]
        for v in queue:
            for i, s in self.rows[v]:
                w = self.ends[i][s == 1]
                if w not in self.parent:
                    self.parent[w] = (v, i, s)
                    queue.append(w)
        check(len(self.parent) == self.n, "connected dual")

    def single_defect(self, v, p):
        # Move the unit defect along the tree path from triangle 0 to v.
        z = [0]*len(self.arcs)
        while v != 0:
            v, i, s = self.parent[v]
            z[i] = s % p
        return z

    def defects(self, z, p, charge):
        return [(sum(s*z[i] for i, s in row) - (charge if v == 0 else 0)) % p
                for v, row in enumerate(self.rows)]

    def lift(self, z, d, p, errors, rng):
        frames = {x: rng.choice(G) for x in self.vertices}
        frames[self.anchor] = one
        powers = (one, d, inv[d])
        # Each directed side has one endpoint label in the dual flow graph.
        h = [triple(inv[frames[x]], powers[t], frames[y])
             for (x, y), t in zip(self.arcs, z, strict=True)]
        # At the exceptional tail v use d^(-1) h instead of h. The head
        # at w still reads h^(-1). At r the two inner reads below pair
        # with these two labels, and its bridge reads d^(-1).
        changed = mul[inv[d]][h[0]]
        expected = mul[powers[(z[0]-1) % p]][frames[self.arcs[0][1]]]
        check(changed == expected, "merged subdivision")
        at_r = (h[0], inv[changed], inv[d])
        check(triple(*at_r) == one and mul[at_r[2]][d] == one, "subdivision and bridge")
        pairs = [[] for _ in h]
        bad = []
        for v, row in enumerate(self.rows):
            labels = []
            for i, s in row:
                g = inv[h[i]] if s == -1 else (h[i] if i else changed)
                pairs[i].append(g)
                labels.append(g)
            actual = triple(*labels)
            first, sign = row[0]
            frame = frames[self.arcs[first][sign == -1]]
            expected = triple(inv[frame], powers[errors[v]], frame)
            check(actual == expected, "face product")
            if actual != one:
                bad.append(v)
        for i, (a, b) in enumerate(pairs):
            if i:
                check(mul[a][b] == one, "ordinary inverse pair")
            else:
                check(mul[a][at_r[1]] == mul[b][at_r[0]] == one, "split inverse pairs")
        return bad


def run(L, p, pairs, rng):
    S = Surface(L)
    t = L*L
    b = cycles[0]
    counts = Counter()

    def trial(readings, factors, z, omitted=None):
        d1, d2 = factors
        counts["order sensitive"] += path(readings, d1, d2)
        charge = int(mul[d1][d2] != one)
        errors = S.defects(z, p, charge)
        bad = [v for v, error in enumerate(errors) if error]
        if omitted is not None:
            check(bad == [omitted], "designated defect")
        if not charge:
            check(not bad and d1 == d2 == one, "accepting control")
        for d in (d1, d2):
            check(S.lift(z, d, p, errors, rng) == bad, "source and lifted defects")
        counts["paired lifts"] += 1
        counts["one defect"] += int(omitted is not None)

    for target in G:
        # Keep t-1 unrestricted group elements, then realize the desired
        # product at the last position. Include the accepting case.
        readings = [rng.choice(G) for _ in range(t-1)]
        reverse = one
        for g in readings:
            reverse = mul[g][reverse]
        readings.append(triple(inv[target], b, inv[reverse]))
        if target == one:
            trial(readings, (one, one), [0]*len(S.arcs))
        else:
            trial(readings, pairs[target], [rng.randrange(p) for _ in S.arcs])
    # The unpinned full word has identity readings. Every source triangle
    # can be made the sole violated triangle in each copy.
    for v in range(S.n):
        trial([one]*t, pairs[b], S.single_defect(v, p), v)
    check(L == 1 or counts["order sensitive"] > 0, "missing order-sensitive test")
    print(f"L={L}, p={p}, t={t}. Paired lifts {counts['paired lifts']}, "
          f"single defects {counts['one defect']}, "
          f"order-sensitive products {counts['order sensitive']}.")


if __name__ == "__main__":
    rng = Random(31017)
    for p in (2, 3):
        pairs = factorizations(p)
        for L in (1, 2, 3, 4):
            run(L, p, pairs, rng)
