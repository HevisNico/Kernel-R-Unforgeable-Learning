#!/usr/bin/env python3
"""Build the physical triples and check their degrees and packing counts.

The three permutations are test wirings. Expansion for the asymptotic
family is an existence argument, not inferred from these samples.
"""

from collections import Counter
from random import Random

from constants import check, cycles, inv, mul, one, perms, rows, triple
from spheres import mesh


def core(L):
    """Vertex rotations. A nonnegative integer is a half-edge name."""
    pairs, stars, bridges = [], [], []

    def pair():
        p = (2*len(pairs), 2*len(pairs)+1)
        pairs.append(p)
        return p

    t = L*L
    for _ in range(2):
        ends = {}
        faces = mesh(L)
        first = faces[0][0:2]
        for face in faces:
            for a, b in zip(face, face[1:]+face[:1]):
                if (b, a) in ends:
                    continue
                if (a, b) == first:
                    u, r = pair()
                    s, v = pair()
                    bridge, attach = pair()
                    bridges.append(attach)
                    stars.append((s, r, bridge))
                else:
                    u, v = pair()
                ends[a, b], ends[b, a] = u, v
        for face in faces:
            stars.append(tuple(ends[a, b] for a, b in zip(face, face[1:]+face[:1])))
    left = bridges[0]
    path = []
    for i in range(t):
        if i+1 == t:
            right = bridges[1]
        else:
            right, following = pair()
        path.append((left, right))
        if i+1 < t:
            left = following
    check(len(stars) == 24*L*L+2 and len(pairs) == 36*L*L+t+3, "core counts")
    check(sorted(x for s in stars+path for x in s) == list(range(2*len(pairs))), "half edges")
    return pairs, stars, path


def build(L):
    pairs, stars, path = core(L)
    t, q = L*L, len(pairs)
    values = [one]*(2*q)
    lines = [(s, one) for s in stars]

    def packet(count):
        modules = []
        for g in cycles[:count]:
            start = len(values)
            values.extend([one]*4+[inv[g]]*4)
            modules.append(start)
            for i, row in enumerate(rows):
                lines.append((tuple(start+j for j in row), one if i < 8 else g))
        if count == 2:
            x, y = modules
            lines.append(((x, y, y+1), one))
            return (x+1,)
        lines.append((tuple(modules), one))
        return tuple(start+1 for start in modules)

    triples = [packet(3) for _ in pairs]
    rng = Random(8801+L)
    for k in range(3):
        perm = list(range(q))
        rng.shuffle(perm)
        for j, (u, v) in enumerate(pairs):
            lines.append(((u, v, triples[perm[j]][k]), one))
    exceptions = []
    for j, (u, v) in enumerate(path):
        outlet, = packet(2)
        exceptions.append((len(lines), outlet))
        lines.append(((u, v, outlet), cycles[0] if not j else one))
    V, M = len(values), len(lines)
    check((V, M) == (26*q+16*t, 34*q+24*t+2+t+21*t), "physical counts")
    check(4*V == 3*M, "degree sum")
    check(len({frozenset(s) for s, _ in lines}) == M and
          all(len(set(s)) == 3 for s, _ in lines), "simple host")
    degree = Counter(v for row, _ in lines for v in row)
    check(degree == Counter({i: 4 for i in range(V)}), "wrong occurrence counts")
    failed = [i for i, (row, b) in enumerate(lines) if triple(*(values[j] for j in row)) != b]
    check(failed == [exceptions[0][0]], "one-line repair")

    # Cover all but five ports using one variable lesson per name
    # and all line lessons other than the first path line.
    check(236*V + 5*(M-1) == 182*M-5, "packing size after deletion")
    # Change just the reading at the first path outlet. The path lesson
    # now works without altering any of the three internal incidences.
    j, outlet = exceptions[0]
    row, b = lines[j]
    check(row[2] == outlet and triple(values[row[0]], values[row[1]], b) == b,
          "path repair by split pin")
    check(236*(V-t) + 5*M == 182*M-236*t, "fixed weight on group words")
    print(f"L={L}, t={t}, edges={q}, variables={V}, lines={M}, ports={182*M}.")
    print(f"  Lines failing at the reference assignment: 1. Group word weight {182*M-236*t}.")


def program():
    # A commutator of two 5-cycles is a 5-cycle, for the pair below.
    x = perms.index((1, 2, 3, 4, 0))
    y = perms.index((1, 3, 0, 4, 2))
    z = mul[mul[x][y]][mul[inv[x]][inv[y]]]
    check(perms[z] == (4, 3, 0, 2, 1), "wrong commutator")
    for a in (x, y, z):
        orbit = [0]
        for _ in range(4):
            orbit.append(perms[a][orbit[-1]])
        check(len(set(orbit)) == 5, "expected a five-cycle")
    # The two sums from the earlier example can use an order-two and
    # an order-three element. Their powers commute only if one is identity.
    u = perms.index((1, 0, 3, 2, 4))
    v = cycles[0]
    for i, a in enumerate([one, u]):
        for j, b in enumerate([one, v, inv[v]]):
            check((mul[a][b] == mul[b][a]) == (i == 0 or j == 0), "commuting powers")
    print("Five-cycle commutator checked. All six pairs of residue classes checked.")


if __name__ == "__main__":
    for length in (1, 2, 3, 5):
        build(length)
    program()
