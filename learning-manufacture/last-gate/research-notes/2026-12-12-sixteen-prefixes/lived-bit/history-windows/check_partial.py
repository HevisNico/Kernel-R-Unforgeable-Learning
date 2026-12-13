"""Finite tests of partial.py. The model finder below is exponential."""
from itertools import combinations, product
from random import Random

from check_windows import models, raw_covers
from history_windows import replay
from partial import decide_with_producer, layout, restrict


def value(word, literal):
    return int(word[abs(literal) - 1] == (literal > 0))


def assignments(n, rows):
    """Enumerate exact-one models directly without the M2 compiler."""
    for word in product((0, 1), repeat=n):
        if all(sum(value(word, lit) for lit in row) == 1 for row in rows):
            yield word


def check_board(n, rows, marked):
    info = layout(n, rows, marked)
    board = info.board
    p = sum(len(row) == 2 for row in rows)
    q = len(rows) - p
    g = 3 * n + 3 + 18 * p + 45 * q
    assert len(board.pairs) == 1 + 3 * g
    assert info.fixed.keys().isdisjoint(info.literals)
    assert info.fixed.keys() | info.literals.keys() == set(range(g))
    assert len(info.fixed) == 2 + 6 * p + 9 * q
    assert sum(x == 3 for x in info.fixed.values()) == 2

    seen = []
    observed = [set() for _ in range(g)]
    for bits in raw_covers(board):
        full, gains = replay(board.repaired_order(bits))
        assert full == board.universe and gains[-2:] == (0, 0)
        readings = gains[2:-2:6]
        assert len(readings) == g
        assert all(gains[:-2:2]) and not any(gains[1:-2:2])
        assert all(sum(gains[i:i+6]) == 7 for i in range(2, len(gains) - 2, 6))
        wires = dict(zip(board.wires, bits[1:]))
        assignment = tuple(wires[hi] for _, hi in board.selectors)
        assert assignment[marked - 1] == bits[0]
        seen.append(assignment)
        for pos, gain in enumerate(readings):
            observed[pos].add(gain)
            if pos in info.fixed:
                assert gain == info.fixed[pos]
            else:
                assert gain == 2 + value(assignment, info.literals[pos])
                assert value(assignment, info.decode(pos, gain))
    assert sorted(seen) == list(assignments(n, rows))
    if len(rows) <= 1:
        # All variables can take both values on these instances.
        assert {i for i, gains in enumerate(observed) if len(gains) == 1} == set(info.fixed)
    return len(seen), g


def check_padding():
    """Extra measurements can change the fixed fraction without fixing a variable."""
    rows = [(1, 2, 3)]
    extra = 4543
    original = layout(3, rows)
    padded = layout(3, rows, switch_triples=extra)
    board = padded.board
    assert len(board.universe) == len(original.board.universe) + 7 * extra
    assert len(padded.fixed) == 4554 and len(padded.literals) == 46
    assert len(padded.fixed) * 100 == 99 * (len(padded.fixed) + len(padded.literals))
    for bit in (0, 1):
        state, steps = replay(board.reference(bit))
        assert state == board.universe and steps[-1] == 1
        # Four initial attempts, then the ordinary wire and equation triples.
        start = 4 + 6 * (len(original.board.wires) // 3 - 2)
        assert steps[start:start + 6 * extra] == (2, 0, 2, 0, 3, 0) * extra

    projected = []
    for bits in raw_covers(board):
        # The two original final groups account for the last six bits.
        cut = len(bits) - 6 - 3 * extra
        assert bits[cut:-6] == (1,) * (3 * extra)
        word = bits[:cut] + bits[-6:]
        projected.append(word)
        state, steps = replay(board.repaired_order(bits))
        assert state == board.universe
        _, baseline = replay(original.board.repaired_order(word))
        assert steps[2 * cut:2 * cut + 6 * extra] == (3, 0, 2, 0, 2, 0) * extra
        assert steps[:2 * cut] + steps[2 * cut + 6 * extra:] == baseline
        readings = steps[2:-2:6]
        assert all(readings[i] == gain for i, gain in padded.fixed.items())
        wires = dict(zip(board.wires, bits[1:]))
        assignment = tuple(wires[hi] for _, hi in board.selectors)
        assert all(readings[i] == 2 + value(assignment, lit) for i, lit in padded.literals.items())
    assert len(projected) == 3 and sorted(projected) == sorted(raw_covers(original.board))
    print("Repeated switch triples: 4554 of 4600 gains fixed (99%), all 3 repairs preserved.")


def check_pins(n, rows):
    feasible = list(assignments(n, rows))
    for var in range(1, n + 1):
        for literal in (var, -var):
            reduced = restrict(rows, literal)
            possible = reduced is not None and any(assignments(n, reduced))
            assert possible == any(value(w, literal) for w in feasible)
            if reduced is not None:
                assert all(len(row) in (2, 3) and var not in map(abs, row) for row in reduced)


def find_model(n, rows, prefix=()):
    """Independent exhaustive oracle for testing the conditional reduction."""
    for row in rows:
        known = [value(prefix, x) for x in row if abs(x) <= len(prefix)]
        if sum(known) > 1 or (len(known) == len(row) and sum(known) == 0):
            return None
    if len(prefix) == n:
        return prefix
    for bit in (0, 1):
        result = find_model(n, rows, prefix + (bit,))
        if result is not None:
            return result
    return None


def check_reduction():
    rng = Random(6613)
    calls = unsat_calls = 0

    def produce(n, rows, info):
        nonlocal calls, unsat_calls
        calls += 1
        word = find_model(n, rows)
        if word is None:
            # Give a well-formed but untrustworthy answer on a no instance.
            unsat_calls += 1
            word = (0,) * n
        pos = rng.choice(list(info.literals))
        return {**info.fixed, pos: 2 + value(word, info.literals[pos])}

    cases = [[], [()], [(1,), (-1,)], [(1, 1, -2)], [(1, 1, 1), (-1, -1, -1)],
             [(1, 2), (-1, 2), (1, -2), (-1, -2)]]
    for _ in range(70):
        cases.append([tuple(rng.choice((-3, -2, -1, 1, 2, 3)) for _ in range(rng.randint(1, 3)))
                      for _ in range(rng.randint(1, 4))])
    for clauses in cases:
        assert decide_with_producer(3, clauses, produce) == any(models(3, clauses))
    assert unsat_calls > 0
    print(f"Conditional reduction: {len(cases)} CNFs, {calls} calls to an exponential oracle, "
          f"{unsat_calls} calls on unsatisfiable inputs.")


def main():
    rows = [tuple(i * sign for i, sign in zip(variables, signs))
            for size in (2, 3) for variables in combinations((1, 2, 3), size)
            for signs in product((-1, 1), repeat=size)]
    boards = covers = gains = pin_tests = 0
    for size in range(4):
        for system in combinations(rows, size):
            check_pins(3, system)
            pin_tests += 6
            if size > 2:
                continue
            for mark in range(1, 4):
                count, g = check_board(3, system, mark)
                boards += 1
                covers += count
                gains += count * g
    assert (boards, covers, gains, pin_tests) == (633, 1104, 65736, 8106)
    print(f"{boards} marked boards, {covers} full writer sets, {gains} first gains checked.")
    print(f"{pin_tests} signed restrictions compared with exhaustive truth tables.")
    example = layout(3, [(1, 2, 3)])
    print(f"One positive triple: {len(example.fixed)} fixed and "
          f"{len(example.literals)} literal readings in each of 3 repairs.")
    check_padding()
    check_board(4, [(4, -2, 3), (3, 1), (4, -2, 3)], 3)
    check_reduction()
    print("All checks passed.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    main()
