"""Supply the missing public predictor to the existing nine-board pruning loop.

Run with history-windows/one-more present. This is the matrix interface of
prune.py. The independent physical opening reader is in reader.py.
"""
from pathlib import Path
import sys
from cnf import bit

WIN = Path(__file__).resolve().parent.parent/'history-windows'
sys.path.insert(0, str(WIN/'one-more'))
from cells import build, CELLS
from prune import rotate


def early(matrix, n):
    """The first bit of some real cell, without a witness or a cell label."""
    if set(matrix) != set(CELLS) or n < 0:
        raise ValueError('Need a 3 by 3 matrix and its public variable count.')
    # Variable 1 is the requested gain minus two. 2..10 select cells.
    gates = [tuple(range(2, 11))]
    for j, (a, b) in enumerate(CELLS, 2):
        value = (a+b+(a != 0)) % 3 == 0
        gates.append((-j, 1 if value else -1))
        for c in matrix[a, b]:
            if any(type(x) is not int or not 1 <= abs(x) <= n for x in c):
                raise ValueError('Invalid cell literal.')
            gates.append((-j,) + tuple(x+10 if x > 0 else x-10 for x in c))
    return bit(gates)


def predict(matrix, n, grid):
    """Drop-in predictor for one call. It does not get the shift."""
    return grid.transfer(early(matrix, n))


def nine(matrix, n):
    """When the base and shifts are known, one call gives all nine choices."""
    value = early(matrix, n)
    answers = {}
    for shift in CELLS:
        moved = {rotate(k, shift): f for k, f in matrix.items()}
        g = build(moved, n, labels_only=True)
        answers[shift] = g.transfer(value, shift)
    return value, answers
