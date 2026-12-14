"""Compile masked row choices to an ordinary free-order M2 recording.

An instance has t tables of sizes in [1, P]. A link (i, j, a, b) requires
a[x_i] == b[x_j]. Row numbers and projection keys are zero based. Only
the public ordered supports go to a selector.
"""
from bisect import bisect_right
from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'reads'))
from wiring import wire


def parity(x):
    return x.bit_count() & 1


def pack(values, width):
    return sum(value << (width*i) for i, value in enumerate(values))


def projections(mask, chosen, width):
    return tuple(parity((mask >> (width*i)) & x) for i, x in enumerate(chosen))


@dataclass(frozen=True)
class Label:
    # Each tag is stable across masks. A mark names at most one base row.
    # A tag's first entry gives the only projection bit it may depend on,
    # with -1 for no dependence.
    tag: tuple
    mark: tuple | None = None


def compile_order(width, sizes, links, mask, seed=87):
    t = len(sizes)
    cap = 1 << width
    if width < 1 or t < 2 or not all(1 <= q <= cap for q in sizes):
        raise ValueError('Expected at least two nonempty tables of size at most P')
    if not 0 <= mask < 1 << (width*t):
        raise ValueError('Bad mask')
    labels, equations = [], []

    def signal(tag, mark=None):
        labels.append(Label(tag, mark))
        return len(labels)-1

    def equal(x, y):
        equations.append(((x,), (y,)))

    plain = (-1, 'R')
    opposite = (-1, 'not R')
    unit = signal(plain)
    r, inv = signal(plain), signal(opposite)
    equations.append(((r, inv), (unit,)))
    # Ensure physical length at least P even on small restricted lists.
    for _ in range(cap):
        equal(unit, unit)

    # Slot keys are (base row, direction) or (row of table 0, bit vector).
    slots = [tuple((a, d) for a in range(q) for d in (0, 1)) for q in sizes]
    slots.append(tuple((a, b) for a in range(sizes[0]) for b in range(1 << t)))
    h = []
    for i, group in enumerate(slots):
        status = {}
        for u in group:
            a, aux = u
            d = aux if i < t else parity(aux)
            mark = (i if i < t else 0, a)
            status[u] = signal(plain, mark)
            g = signal(plain if d else opposite, mark)
            equations.append(((inv if d else r, g), (status[u],)))
        h.append(status)

    def path(i, key, bit, number):
        # Sort by key, then by base row, then the remaining slot data.
        order = sorted(slots[i], key=lambda u: (key(u), u[0], u[1]))
        levels = [key(u) for u in order]
        z = [r]
        previous, negative = r, inv
        for s, u in enumerate(order):
            if s+1 == len(order):
                current, complement = inv, r
            else:
                mark = (i if i < t else 0, u[0])
                # Record the observed key on bit-sorted paths, never the mask.
                cut = (bit, number, levels[s] if bit >= 0 else None, u[0])
                current = signal((*cut, 0), mark)
                complement = signal((*cut, 1), mark)
                equations.append(((current, complement), (unit,)))
            direction = u[1] if i < t else parity(u[1])
            side = (current, negative) if direction else (complement, previous)
            equations.append((side, (h[i][u],)))
            previous, negative = current, complement
            z.append(current)
        return levels, z

    def link(i, j, left, right, bit, number):
        a, za = path(i, left, bit, 2*number)
        b, zb = path(j, right, bit, 2*number+1)
        for v in sorted(set(a) | set(b))[:-1]:
            equal(za[bisect_right(a, v)], zb[bisect_right(b, v)])

    links = tuple(links)
    for ell, (i, j, a, b) in enumerate(links):
        if not (0 <= i < j < t and len(a) == sizes[i] and len(b) == sizes[j]):
            raise ValueError('Bad comparison')
        link(i, j, lambda u: a[u[0]], lambda u: b[u[0]], -1, ell)
    link(0, t, lambda u: u[0], lambda u: u[0], -1, len(links))
    for i in range(t):
        local = mask >> (width*i)
        link(i, t, lambda u: parity(local & u[0]), lambda u: (u[1] >> i) & 1,
             i, len(links)+1+i)
    representatives = [status[u] for status in h for u in status]
    return wire(0, labels, equations, {}, unit, representatives, seed)


def pin_choices(template, width, sizes, mask, chosen):
    """Test oracle only. Pin the common sums for a hypothetical base tuple."""
    b = projections(mask, chosen, width)
    phase = sum(b) % 2
    selected = [2*x+phase for x in chosen]
    selected.append((chosen[0] << len(sizes))+pack(b, 1))
    lengths = [2*q for q in sizes]+[sizes[0] << len(sizes)]
    statuses = [int(j != pick) for length, pick in zip(lengths, selected)
                for j in range(length)]
    return list(zip(template.switches, statuses, strict=True))
