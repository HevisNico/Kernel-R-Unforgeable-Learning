"""Small instances of the nine-cell family. d=0 and m=1 give four points per mask."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'one-more'))
from cells import build, CELLS, FALSE
from prune import rotate


def two_rows(masks):
    """A path takes one entire row. A blocker marks one ban in each row.

    Bit k+2*y denotes the point with first coordinate k and second y.
    The extra constant-zero wire keeps clause shape invariant when a ban changes.
    """
    assert 1 <= len(masks) <= 8 and all(0 <= d < 16 for d in masks)
    z = 1
    pos = (2, 3)
    proof = [tuple(range(4+4*j, 8+4*j)) for j in range(len(masks))]
    n = 3+4*len(masks)
    common = [(-z,)]
    prior = []
    matrix = dict.fromkeys(CELLS, FALSE)
    for j, bans in enumerate(masks):
        allowed = [(pos[0], pos[1]), (-pos[0], -pos[1])]
        for e in range(4):
            allowed.append((-(pos[e % 2] if bans >> e & 1 else z),))
        matrix[CELLS[1+j]] = tuple(common+prior+allowed)
        q = proof[j]
        for x in (0, 1):
            prior.extend(((q[x], q[x+2]), (-q[x], -q[x+2])))
        for e in range(4):
            prior.append((-(z if bans >> e & 1 else q[e]),))
    matrix[CELLS[0]] = tuple(common+prior+[(-v,) for v in pos])
    return matrix, n


def board(masks, shift=(0, 0), *, light=True):
    matrix, n = two_rows(masks)
    moved = {rotate(k, shift): f for k, f in matrix.items()}
    return build(moved, n, labels_only=light)


def signature(g):
    """What can a single answer exclude? Include both signs at every position."""
    out = bytearray()
    for pos in g.info.literals:
        for gain in (2, 3):
            bad = g.excluded(pos, gain)
            mask = sum(1 << j for j, k in enumerate(CELLS) if k in bad)
            assert mask.bit_count() >= 2
            out.extend(mask.to_bytes(2, 'little'))
    return out


def zero_certificate(masks):
    """A witness of cell zero with exactly one blocked point in each row."""
    bits = [0, 0, 0]
    for bans in masks:
        q = [0]*4
        for x in (0, 1):
            point = next(i for i in [x, x+2] if bans >> i & 1)
            q[point] = 1
        bits.extend(q)
    return tuple(bits)


def pins(g, a, b, word, spares=(0, 0)):
    """Pin only the origins and source bits, leaving the gate and slack rows to solve."""
    origins = ((a+b) % 3, (b-a) % 3)
    ids = [t[j] for t, j in zip(g.origins, origins, strict=True)]
    count = {}
    for wire, flag, d, _ in g.net.avoids:
        side, bank, _, _ = g.net.tags[wire[0]]
        if bank is None or d != 1 or g.net.tags[flag[0]][1] is not None:
            continue
        j = count.get((side, bank), 0)
        if j == 0:
            assert wire == g.spares[side, bank]
        count[side, bank] = j+1
        val = spares[side] if j == 0 else word[j-1]
        ids.append(wire[(origins[side]+int(bank == (a, b)[side])*val) % 3])
    assert len(count) == 6 and set(count.values()) == {len(word)+1}
    return ids


def orientations_for(g, assignment):
    inst = g.info.board
    values = {inst.switch: 1}
    for x, (lo, hi) in enumerate(inst.selectors, 1):
        values[lo], values[hi] = 1-assignment[x], assignment[x]
    for x, y, z in inst.rows:
        if z < 0 and -z != inst.switch:
            values[-z] = values[x]+values[y]
    return (assignment[1],) + tuple(values[j] for j in inst.wires)
