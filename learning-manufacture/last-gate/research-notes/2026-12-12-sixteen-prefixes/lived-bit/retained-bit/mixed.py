"""A no-search comparison of the two public inference methods on PR 66."""
from dataclasses import dataclass

import shortage
from affine import guards
from ports import project
from reader import Work, public_rows, small_steps
from three_pins import check_steps, consequences, derive, parity_bit


@dataclass(frozen=True)
class Evidence:
    bit: int | None
    local_lines: int = 0
    exclusions: tuple = ()


def infer(lessons, delete, opening, *, pins=True, retained=True, relations=True):
    """Return a conditional forced bit or abstain. Never call choose or lift.

    Both sources of units must refer to the same writer IDs. Keep this
    correspondence even while using small indices for the affine masks.
    """
    n, rows = public_rows(lessons, delete, opening)
    clauses = project(n, rows, keep_ids=True)
    if clauses is None:
        return Evidence(None)
    proof = derive(clauses) if pins else []
    if not check_steps(n, rows, proof):
        return Evidence(None)

    extra, methods = [], []
    if retained:
        names = {1: 1}
        def encode(lit):
            dense = names.setdefault(abs(lit), len(names) + 1)
            return dense if lit > 0 else -dense
        reduced = guards([tuple(map(encode, c)) for c in clauses])
        source = {v: k for k, v in names.items()}
        w = Work()
        while reduced and all(len(c) > 1 for c in reduced):
            previous = w.projected
            small_steps(reduced, w)
            if w.projected == previous:
                break
        projected = shortage.clauses_of(reduced)
        for cert in shortage.exclusions(projected, relations=relations):
            t = cert.trigger
            methods.append(cert.method)
            extra.append((-source[abs(t)] if t > 0 else source[abs(t)],))

    # The compiler can repeat a literal to fill a three-slot clause.
    distinct = [tuple(dict.fromkeys(c)) for c in clauses]
    fixed = consequences(distinct, proof + extra)
    bit = None if fixed is None else parity_bit(distinct, fixed)
    return Evidence(bit, len(proof), tuple(methods))
