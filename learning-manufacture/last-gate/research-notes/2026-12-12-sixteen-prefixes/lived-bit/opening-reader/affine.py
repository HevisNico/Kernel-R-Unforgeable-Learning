"""Binary affine equations for the opening reader. No SAT package.

Bit zero of an integer is its constant. The remaining set bits name
variables. An equation holds when the affine form evaluates to zero.
A flat is a tuple of simultaneous equations in reduced echelon form.
None means the empty set. The empty tuple means the entire space.
"""
from collections import defaultdict


def indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def basis(eqs):
    """Triangular equations, with the largest index as pivot."""
    rows = {}
    for value in eqs:
        while value > 1:
            i = value.bit_length() - 1
            if i not in rows:
                rows[i] = value
                break
            value ^= rows[i]
        if value == 1:
            return None
    return rows


def flat(eqs):
    rows = basis(eqs)
    if rows is None:
        return None
    pivots = sum(1 << i for i in rows)
    for i in sorted(rows):
        value = rows[i]
        for j in indices((value ^ (1 << i)) & pivots):
            value ^= rows[j]
        rows[i] = value
    return tuple(rows[i] for i in sorted(rows, reverse=True))


def substitute(row, images):
    out = row & 1
    for i in indices(row & ~1):
        out ^= images[i]
    return out


def solve_linear(eqs, n):
    """Return all variable images in independent, densely numbered bits.

    Keep the opening as variable 1 if it is free.
    """
    rows = basis(eqs)
    if rows is None:
        return None
    images = [0]
    free = 0
    for i in range(1, n + 1):
        if i in rows:
            images.append(substitute(rows[i] ^ (1 << i), images))
        else:
            free += 1
            images.append(1 << free)
    return images


def compress_parallel(bad):
    """The union of two distinct parallel binary flats is a flat."""
    groups = defaultdict(list)
    for cube in bad:
        groups[tuple(v >> 1 for v in cube)].append(cube)
    out = set()
    for family in groups.values():
        it = iter(sorted(family))
        for a in it:
            b = next(it, None)
            if b is None:
                out.add(a)
                break
            i = next(i for i, x in enumerate(a) if x != b[i])
            out.add(flat(x if x == b[j] else x ^ a[i]
                         for j, x in enumerate(a) if j != i))
    return out


def support(cube):
    mask = 0
    for v in cube:
        mask |= v
    return mask & ~1


def split(cube, bit):
    """While guard holds, the pivot value making row zero is forbidden."""
    row = next(v for v in cube if v & bit)
    return row, tuple(v ^ row if v & bit else v for v in cube if v != row)


def conflict(left, right):
    """Disagreement of two demands. Both pivots cancel."""
    a, ga = left
    b, gb = right
    return flat((*ga, *gb, a ^ b ^ 1))


def evaluate(row, point):
    return (row & (point | 1)).bit_count() & 1


def contains(cube, point):
    return not any(evaluate(v, point) for v in cube)


def guards(clauses, mark=1):
    """A clause fails on one affine flat. Exchange the mark with variable 1."""
    if type(mark) is not int or mark < 1:
        raise ValueError('Invalid mark.')
    bad = set()
    for c in clauses:
        eqs = []
        for v in c:
            if type(v) is not int or not v:
                raise ValueError('Expected nonzero signed integers.')
            i = abs(v)
            j = 1 if i == mark else mark if i == 1 else i
            eqs.append((1 << j) | int(v < 0))
        cube = flat(eqs)
        if cube is not None:
            bad.add(cube)
    return bad
