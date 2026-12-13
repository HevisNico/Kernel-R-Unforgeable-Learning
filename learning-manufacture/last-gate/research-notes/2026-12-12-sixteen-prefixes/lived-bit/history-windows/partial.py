"""Partial first-pair gains for the three-pair compiler.

Inputs are signed exact-one constraints with two or three distinct variables
per row. Public positions are zero-based. Formula variables are one-based.
No part of the layout construction calls a SAT solver.
"""
from dataclasses import dataclass
from itertools import combinations

from history_windows import Instance, compile_formula


@dataclass
class Layout:
    board: Instance
    fixed: dict       # position -> gain (2 or 3)
    literals: dict    # position -> signed literal, with gain 2 + its truth value

    def decode(self, position, gain):
        """Return the signed variable made true by a literal reading."""
        literal = self.literals[position]
        if gain not in (2, 3):
            raise ValueError("A first gain must be two or three")
        return literal if gain == 3 else -literal


def layout(n, constraints, marked=1, *, switch_triples=0):
    """Expand exact-one rows into OR clauses and classify every first gain.

    Wires and equation rows appear in the order of compile_formula. Here a
    symbol is a signed literal or 0 for false. None denotes the constant
    true switch, including any repeated triples and the final group.
    """
    clauses = []
    wires = [None]
    equations = []
    for i in range(1, n + 1):
        wires.extend((-i, i))
        equations.append(-i)

    for row in map(tuple, constraints):
        d = len(row)
        assert d in (2, 3) and len({abs(x) for x in row}) == d
        assert all(1 <= abs(x) <= n for x in row)
        # At least one. Under exact-one each winner is its own literal.
        clauses.append(row)
        wires.extend(row)
        if d == 3:
            wires.append(-row[0])  # y
        equations.extend(row[:d - 1])
        for i, winner in enumerate(row):
            for j in range(i + 1):
                # Slack for an earlier position is 1 - L_j - L_i.
                wires.append(row[3 - i - j] if d == 3 and j < i else 0)
                equations.append(winner)

        # At most one. For (~a OR ~b), the second position wins iff a.
        for i, j in combinations(range(d), 2):
            a, b = row[i], row[j]
            clauses.append((-a, -b))
            remainder = row[3 - i - j] if d == 3 else 0
            wires.extend((-a, a, 0, 0, remainder))
            equations.extend((-a, -a, a, a))

    board = compile_formula(n, clauses, marked, switch_triples=switch_triples)
    assert len(wires) == len(set(board.wires)) and len(equations) == len(board.rows)
    symbols = wires + equations + [None] * switch_triples + [-marked, None]
    assert 3 * len(symbols) == len(board.wires)
    fixed = {i: 3 if x is None else 2 for i, x in enumerate(symbols) if not x}
    literals = {i: x for i, x in enumerate(symbols) if x}
    return Layout(board, fixed, literals)


def to_exact_one(n, clauses):
    """Equisatisfiable exact-one triples for nonempty clauses of size at most 3."""
    rows = []
    original_n = n
    for clause in clauses:
        assert 1 <= len(clause) <= 3
        assert all(1 <= abs(x) <= original_n for x in clause)
        literals = tuple(clause) + (clause[-1],) * (3 - len(clause))
        winners = (n + 1, n + 2, n + 3)
        rows.append(winners)
        for i, (w, literal) in enumerate(zip(winners, literals), 4):
            rows.append((w, n + i, -literal))
        n += 6
    return n, rows


def restrict(rows, true_literal):
    """Pin one signed variable and propagate exact-one constraints.

    Return the remaining rows of size two or three, or None on contradiction.
    A unit row requires its literal to be true. Overlapping rows can imply
    incompatible units, so retain every pin during propagation.
    """
    pending = [true_literal]
    assigned = set()
    while pending:
        literal = pending.pop()
        if -literal in assigned:
            return None
        if literal in assigned:
            continue
        assigned.add(literal)
        remaining = []
        for row in rows:
            if literal in row:
                pending.extend(-x for x in row if x != literal)
                continue
            reduced = tuple(x for x in row if x != -literal)
            if len(reduced) == 1:
                pending.extend(reduced)
            else:
                remaining.append(reduced)
        rows = remaining
    return rows


def decide_with_producer(n, clauses, produce):
    """Conditional reduction only. The caller must supply the proposed rule.

    On satisfiable inputs produce(n, rows, info) must give more distinct
    readings than len(info.fixed), each individually extendible. A total
    function returning any subset of syntactically valid readings on other
    inputs suffices. No satisfiability test is available inside this routine.
    """
    clauses = tuple(map(tuple, clauses))
    if any(not c for c in clauses):
        return False
    _, rows = to_exact_one(n, clauses)
    while rows:
        names = sorted({abs(lit) for row in rows for lit in row})
        index = {x: j for j, x in enumerate(names, 1)}
        current = [tuple(index[abs(x)] if x > 0 else -index[-x] for x in row)
                   for row in rows]
        n = len(names)
        info = layout(n, current)
        answers = produce(n, current, info)
        if len(answers) <= len(info.fixed):
            return False
        for position, gain in answers.items():
            if position in info.literals and gain in (2, 3):
                rows = restrict(current, info.decode(position, gain))
                break
        else:
            return False
        if rows is None:
            return False
        assert len({abs(x) for row in rows for x in row}) < n
    return True
