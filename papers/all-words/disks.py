#!/usr/bin/env python3
"""Check the two endpoint disks with one varying displayed incidence.

The four copies of a displayed slot use one common face or line reading.
Its three tie readings are identity. A coherent pin is identity throughout.
Unchanged occurrence-tree links transmit equality. We retain one link
per orientation between an inner face and the corresponding inverse line.
Run with Python 3 and the standard library.
"""

from collections import Counter
from itertools import permutations


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def even(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0


perms = [p for p in permutations(range(5)) if even(p)]
index = {p: i for i, p in enumerate(perms)}
G = range(len(perms))
one = index[tuple(range(5))]
mul = [[index[tuple(x[i] for i in y)] for y in perms] for x in perms]
inv = [index[tuple(p.index(i) for i in range(5))] for p in perms]


def triple(x, y, z):
    return mul[mul[x][y]][z]


# Positive indices label P_i, Q_i, R_i, S_i in that order. The two
# radial families become parallel when the boundary collapses to *.
P, Q, R, S, H = [range(i, i+9) for i in (1, 10, 19, 28, 37)]
edges = range(1, 37)
vertices = range(11)  # ring 0..8, center 9, boundary * 10
ends = {}
faces = []
for i in range(9):
    j = (i+1) % 9
    ends[P[i]] = ends[Q[i]] = (10, i)
    ends[R[i]] = (i, j)
    ends[S[i]] = (9, i)
    faces.extend([(H[i], Q[i], -P[i]), (P[j], -R[i], -Q[i]),
                  (S[i], R[i], -S[j])])
where = {side: f for f, row in enumerate(faces) for side in row}


def trees(target):
    """Include the selected inner edge first. Check the complementary tree."""
    parts = list(vertices)
    tree = set()
    dual = [[] for _ in faces]
    for e in [target] + [e for e in edges if e != target]:
        a, b = (parts[v] for v in ends[e])
        if a != b:
            parts = [a if c == b else c for c in parts]
            tree.add(e)
        else:
            for side in (e, -e):
                dual[where[side]].append((where[-side], side))
    check(target in tree and len(tree) == 10 and len(set(parts)) == 1, "primal tree")
    check(sum(map(len, dual)) == 2*(len(faces)-1), "dual edge count")
    return tree, dual


def elimination(dual, outlet):
    """Record the unknown side and its two successors in cyclic order."""
    order = [(where[outlet], outlet)]
    seen = {where[outlet]}
    for f, incoming in order:
        for neighbor, side in dual[f]:
            if side == incoming:
                continue
            check(neighbor not in seen, "dual cycle")
            seen.add(neighbor)
            order.append((neighbor, -side))
    check(len(order) == len(faces), "disconnected dual")
    result = []
    for f, side in reversed(order):
        j = faces[f].index(side)
        result.append((side, faces[f][(j+1) % 3], faces[f][(j+2) % 3]))
    return result


def local(kind, slot, g):
    """Solve both links uPQ=vPQ=1 and the inverse line v0 v1 E=1.

    The face uses u and the inverse uses v. Each link has two private
    auxiliaries. An unpinned auxiliary can be chosen freely when neither
    auxiliary is displayed. The remaining equations determine the readings.
    """
    rows = [["u0", "P0", "Q0"], ["v0", "P0", "Q0"],
            ["u1", "P1", "Q1"], ["v1", "P1", "Q1"], ["v0", "v1", "E"]]
    on_face = ["u0", "u1"]
    val = {"E": one, "display": g}
    if kind == "face":
        val[on_face[slot]] = one
        on_face[slot] = "display"
    elif kind == "inverse":
        val[rows[4][slot]] = one
        rows[4][slot] = "display"
        if slot == 2:
            val["u0"] = one  # coherent pin on the first link
    elif kind == "link":
        i, j = divmod(slot, 3)
        val[rows[i][j]] = one
        rows[i][j] = "display"
        if j != 0:
            val["v"+str(i//2)] = one  # coherent pin at the inverse
    elif kind == "tree":
        val["u0"] = one  # one link pin on a nontarget primal edge
    else:
        raise ValueError(kind)

    for side in ("0", "1"):
        if "Q"+side not in val:
            val["P"+side] = one
    pending = rows
    while pending:
        rest = []
        for row in pending:
            missing = [j for j, x in enumerate(row) if x not in val]
            if len(missing) > 1:
                rest.append(row)
                continue
            if missing:
                j = missing[0]
                a, b = val[row[(j+1) % 3]], val[row[(j+2) % 3]]
                val[row[j]] = inv[mul[a][b]]
            check(triple(*(val[x] for x in row)) == one, "local equation")
        check(len(rest) < len(pending), "unresolved link system")
        pending = rest
    return tuple(val[x] for x in on_face)


def patterns():
    """Cache the 17 local placements, independent of the edge number."""
    check(local("tree", 0, one) == (one, one), "tree pin")
    for x in G:
        # On an ordinary edge both link endpoints have the same reading.
        check(triple(x, one, inv[x]) == triple(x, inv[x], one) == one,
              "unchanged link or inverse")
    for kind, width in (("face", 2), ("inverse", 3), ("link", 12)):
        for slot in range(width):
            readings = [local(kind, slot, g) for g in G]
            check(any(all(a[i] == one for a in readings) for i in (0, 1)),
                  "both faces vary")
            yield kind, slot, readings


def lift(target, tree, order, outlet, pair):
    """Lift from the leaves to the outlet, then recheck every disk face."""
    val = {side: one for e in tree for side in (e, -e)}
    val.update({h: one for h in H if h != outlet})
    val[target], val[-target] = pair
    for side, a, b in order:
        check(side not in val and a in val and b in val, "elimination order")
        val[side] = inv[mul[val[a]][val[b]]]
        if side != outlet:
            val[-side] = inv[val[side]]
    for x, y, z in faces:
        check(triple(val[x], val[y], val[z]) == one, "disk face")
    for e in edges:
        if e != target:
            check(val[-e] == inv[val[e]], "inverse away from the target")
    return val[outlet]


def main():
    check(len(G) == 60, "group size")
    sides = {s for e in edges for s in (e, -e)} | set(H)
    check(len(faces) == 27 and len(where) == 81 and set(where) == sides,
          "oriented side inventory")
    cases = list(patterns())
    systems = [trees(e) for e in edges]
    print("All 36 selected edges give a primal tree and a dual tree on 27 faces.")
    total = 0
    for title, outlet, excluded in (("First", H[4], ()), ("Second", H[1], (H[0], H[2]))):
        counts = Counter()
        for edge, (tree, dual) in zip(edges, systems):
            order = elimination(dual, outlet)
            for kind, slot, readings in cases:
                side = edge if slot == 0 else -edge
                if kind == "face" and any(where[side] == where[h] for h in excluded):
                    continue  # these outer faces already have a static shift
                values = [lift(edge, tree, order, outlet, pair) for pair in readings]
                check(values == list(G) or values == inv, "outlet is not g or its inverse")
                counts[kind] += 1
        check(counts == {"face": 72-2*len(excluded), "inverse": 108, "link": 432},
              "position counts")
        total += sum(counts.values()) * len(G)
        print(f"{title} disk: {counts['face']} face, {counts['inverse']} inverse, "
              f"{counts['link']} link positions.")
    check(total == 73200, "lift count")
    print(f"All {total} lifts over A5 satisfy every face and transmit g or its inverse.")


if __name__ == "__main__":
    main()
