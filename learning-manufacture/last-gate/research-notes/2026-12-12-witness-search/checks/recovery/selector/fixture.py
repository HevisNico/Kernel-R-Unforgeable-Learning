"""Generate signed variants of the existing degree-four example for tests only."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from linear_guards import base, degree_four_ring, linear_wrap, make_guard
from test_public import scramble


def instance(target=15, seed=None, copies=1):
    raw = linear_wrap(base(target), make_guard(0))
    clauses = list(raw)
    size = max(abs(t) for c in raw for t in c)
    overlay = degree_four_ring(raw)[len(raw):]
    for i in range(copies):
        # Keep each copy's private variables disjoint from the other copies.
        offset = i * 13 * size
        for c in overlay:
            clauses.append(tuple(t if abs(t) <= size else
                                 t + (offset if t > 0 else -offset) for t in c))
    return clauses if seed is None else scramble(clauses, seed)
