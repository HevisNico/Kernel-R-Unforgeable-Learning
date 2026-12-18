"""Projected three-coloring span for a reference with independent nonneighbors.

Coordinates are (reference, neighbor 1, ..., neighbor m). The empty basis
represents an impossible state. No step enumerates or chooses colorings.
"""


def subtract(row, pivot, a):
    return tuple((x - a * y) % 3 for x, y in zip(row, pivot, strict=True))


def basis(rows):
    """Canonical reduced row basis over the three-element field."""
    pivots = {}
    for row in rows:
        row = tuple(x % 3 for x in row)
        for j, pivot in pivots.items():
            if row[j]:
                row = subtract(row, pivot, row[j])
        if not any(row):
            continue
        i = next(j for j, x in enumerate(row) if x)
        if row[i] == 2:
            row = tuple(-x % 3 for x in row)
        for j, pivot in pivots.items():
            if pivot[i]:
                pivots[j] = subtract(pivot, row, pivot[i])
        pivots[i] = row
    return tuple(pivots[i] for i in sorted(pivots))


def initial(m):
    """Start with m neighbors and no constraints among them."""
    return tuple(tuple(int(i == j) for j in range(m + 1)) for i in range(m + 1))


def insert(state, u, v):
    """Intersect with the triangle equation and reject any lost sign."""
    if not state:
        return ()
    n = len(state[0])
    assert 0 < u < n and 0 < v < n and u != v

    def value(row):
        return (row[0] + row[u] + row[v]) % 3

    pivot = next((row for row in state if value(row)), None)
    if pivot is None:
        return state
    # In F3 a nonzero element is its own reciprocal.
    cut = basis(subtract(row, pivot, value(row) * value(pivot)) for row in state)
    if any(all(row[i] == row[0] for row in cut) for i in range(1, n)):
        return ()
    return cut

def contract(matrix_space, n, outside):
    """Split off one endpoint of the only outside edge, using row-major xx^T.

    The outside pair occupies the last two coordinates. The result is a
    projected linear state on the first n-2 vertices and the chosen endpoint.
    """
    assert n >= 3 and outside in (n - 2, n - 1)
    keep = (*range(n - 2), outside)
    return basis(tuple((row[n * i + outside] - row[n * i]) % 3 for i in keep)
                 for row in matrix_space)
