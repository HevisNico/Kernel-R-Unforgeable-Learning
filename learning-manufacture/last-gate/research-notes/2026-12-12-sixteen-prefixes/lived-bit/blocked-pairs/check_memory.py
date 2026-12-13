"""Exhaustive small tests of memory.md. Run with Python 3.10+ and assertions."""
import argparse
from collections import Counter
from itertools import combinations, product
import json

from check import check_connected_regular, words
from memory import bits_for, compile_questions, widths
from replay import regularize, run


class Program:
    """Build the finite fixtures in the NOR basis of replay.py."""

    def __init__(self, n):
        self.n = n
        self.gates = []

    def nor(self, *args):
        index = self.n + len(self.gates)
        self.gates.append(args)
        return index

    def both(self, a, b):
        return self.nor(self.nor(a), self.nor(b))

    def either(self, a, b):
        return self.nor(self.nor(a, b))

    def xor(self, a, b):
        return self.both(self.either(a, b), self.nor(self.both(a, b)))

    def zero(self):
        return self.nor(0, self.nor(0))

    def cnf(self, clauses, offset=0):
        result = self.nor(self.zero())
        for clause in clauses:
            value = self.zero()
            for s in clause:
                assert 1 <= abs(s) <= self.n - offset
                i = offset + abs(s) - 1
                value = self.either(value, i if s > 0 else self.nor(i))
            result = self.both(result, value)
        return result

    def four_clauses(self, signs, x, y):
        values = [self.either(self.xor(x, s), self.xor(y, s + 1))
                  for s in range(signs, signs + 8, 2)]
        return self.both(self.both(*values[:2]), self.both(*values[2:]))

    def select(self, data, address):
        values = list(data)
        assert len(values) == 1 << len(address)
        for i in reversed(address):
            values = [self.either(self.both(self.nor(i), a), self.both(i, b))
                      for a, b in zip(values[::2], values[1::2])]
        return values[0]

    def plan(self, outputs, regular=False):
        plan = compile_questions(self.n, self.gates, outputs)
        assert all(i >= len(outputs) for i in plan.pairs)
        plan.check_shape()
        if regular:
            plan = regularize(plan)
            check_connected_regular(plan)
        return plan


def packed(plan, columns, full, omit=None):
    """One bit per history. Simulate all slots, including both possible orders."""
    assert len(columns) == len(plan.pairs)
    orientations = dict(zip(plan.pairs, columns))
    occupied = [0] * plan.ports

    def step(triple, active):
        a, b, c = triple
        write = active & ~(occupied[a] | occupied[b] | occupied[c])
        occupied[a] |= write
        occupied[b] |= write
        occupied[c] |= write
        return write

    pos = 0
    while pos < len(plan.triples):
        if pos in orientations:
            bit = orientations[pos]
            a, b = plan.triples[pos:pos + 2]
            for active, first, last in ((bit, a, b), (full ^ bit, b, a)):
                before = step(first, active)
                after = step(last, active)
                if omit is None:
                    assert before == after == 0
            pos += 2
        else:
            if pos != omit:
                writes = step(plan.triples[pos], full)
                if omit is None:
                    assert writes in (0, full)  # all slot deltas agree
            pos += 1
    result = occupied[plan.read[0]]
    assert all(z == (result if i in plan.read else full) for i, z in enumerate(occupied))
    if omit is None:
        assert result == full
    return full ^ result


def scalar(plan, bits, answers):
    """Independently replay with the repository's set implementation."""
    order = plan.ordered(bits)
    state, trace = run(order)
    assert len(state) == plan.ports
    for j, bit in enumerate(answers):
        final, _ = run(order[:j] + order[j + 1:])
        assert state - final == (frozenset(plan.read) if bit else frozenset())
    return trace


def simulate(plan, cases, q, oracle, sample=0):
    full = (1 << len(cases)) - 1
    columns = [sum(b << k for k, b in enumerate(col)) for col in zip(*cases)]
    packed(plan, columns, full)
    missing = [packed(plan, columns, full, j) for j in range(q)]
    rows = []
    trace = None
    for k, bits in enumerate(cases):
        answer = tuple((col >> k) & 1 for col in missing)
        assert answer == oracle(bits)
        rows.append(answer)
        if sample and k % sample == 0:
            current = scalar(plan, bits, answer)
            if trace is None:
                trace = current
            assert current == trace
    return rows, trace


def exact_widths(table):
    # Independent definition, using whole rows rather than pairs of labels.
    n = len(table).bit_length() - 1
    counts = []
    for cut in range(n + 1):
        m = 1 << (n - cut)
        counts.append(len({table[k:k + m] for k in range(0, len(table), m)}))
    assert tuple(counts) == widths(table)
    return tuple(counts)


def check_peak(r, formula_table, counts):
    """Check the rectangle count at every cut through the assignment (memory.md)."""
    peak = 2  # both output bits are possible
    size = len(formula_table)
    for k in range(size.bit_length()):
        m = size >> k
        rows = {formula_table[j:j + m] for j in range(0, size, m)}
        nonempty = sum(any(row) for row in rows)
        expected = 1 + ((1 << r) - 1) * nonempty
        assert counts[r + k] == expected
        peak = max(peak, expected)
    assert max(counts) == peak


def value(bits):
    result = 0
    for bit in bits:
        result = 2 * result + bit
    return result


def satisfied(clauses, bits):
    return int(all(any((s > 0) == bits[abs(s) - 1] for s in clause) for clause in clauses))


def four_clauses(signs, x, y):
    return int(all((x ^ a) or (y ^ b) for a, b in zip(signs[::2], signs[1::2])))


def fixed_layout():
    # The eight public signs precede X (4 bits), x, y, i (2 bits) and v.
    p = Program(17)
    f = p.four_clauses(0, 12, 13)
    bit = p.select(range(8, 12), [14, 15])
    plan = p.plan([p.xor(16, p.both(f, bit))], regular=True)
    totals = Counter()
    reference = None
    example = (0, 0, 0, 1, 1, 0, 1)
    for signs in words(8):
        def answer(b):
            return (b[-1] ^ (four_clauses(b[:8], b[12], b[13]) & b[8 + value(b[14:16])]),)

        cases = [signs + x for x in words(9)]
        rows, trace = simulate(plan, cases, 1, answer, 31 if signs[:-1] == example else 512)
        if reference is None:
            reference = trace
        assert trace == reference  # also across different public sign settings
        table = tuple(row[0] for row in rows)
        assert sum(table) == 256
        count = exact_widths(table)
        formula = tuple(four_clauses(signs, *z) for z in words(2))
        check_peak(4, formula, count)
        solutions = [z for z, ok in zip(words(2), formula) if ok]
        assert count[4] == (16 if solutions else 1)
        cost = bits_for(max(count))
        totals[bool(solutions), cost] += 1
        if signs[:-1] == example:
            assert solutions == ([] if signs[-1] else [(1, 1)])
            assert count == ((1,) * 9 + (2,) if signs[-1] else (1, 2, 4, 8, 16, 16, 16, 4, 2, 2))
            print("Signs", ''.join(map(str, signs)), "solutions", solutions, "widths", count, "bits", cost)
    assert plan.ports == len(plan.triples) == 17010
    assert totals == Counter({(False, 1): 24, (True, 4): 200, (True, 5): 32})
    print("Fixed schedule:", plan.ports, "ports and lessons,", 256 * 512, "omission replays.")
    print("Counts by (SAT, peak bits):", sorted(totals.items()))


def other_formulas():
    total = 0
    for r in (2, 4, 8):
        length = r.bit_length() - 1
        for clauses in ([], [()], [(-1,), (1,)], [(1,), (2,)], [(-1, 2), (1, -2)],
                        [(-1, -1, 2), (2, -2)]):
            p = Program(r + 2 + length + 1)
            f = p.cnf(clauses, offset=r)
            bit = p.select(range(r), range(r + 2, r + 2 + length))
            plan = p.plan([p.xor(p.n - 1, p.both(f, bit))], regular=r <= 4)

            def answer(x):
                return (x[-1] ^ (satisfied(clauses, x[r:r + 2]) & x[value(x[r + 2:-1])]),)

            cases = list(words(p.n))
            rows, _ = simulate(plan, cases, 1, answer, int(r == 2 and not clauses))
            table = tuple(row[0] for row in rows)
            assert sum(table) * 2 == len(table)
            count = exact_widths(table)
            formula = tuple(satisfied(clauses, z) for z in words(2))
            check_peak(r, formula, count)
            if any(formula):
                assert count[r] == 1 << r
            else:
                assert max(count) == 2
            total += len(cases)
    print("18 other schedules:", total, "omission replays.")
    print("Rectangle counts match all assignment cuts on 256 + 18 truth tables.")


def order_effect():
    for length in (1, 2, 3):
        r = 1 << length
        costs = []
        for early in (False, True):
            p = Program(r + length + 1)
            if early:
                data, address = range(length, r + length), range(length)
            else:
                data, address = range(r), range(r, r + length)
            plan = p.plan([p.xor(p.n - 1, p.select(data, address))])

            def answer(x):
                index = value(x[i] for i in address)
                return (x[-1] ^ x[data[index]],)

            rows, _ = simulate(plan, list(words(p.n)), 1, answer)
            count = exact_widths(tuple(row[0] for row in rows))
            assert max(count) == (r + 1 if early else 1 << r)
            costs.append(bits_for(max(count)))
        print(f"r={r}. Peak bits, address late / early: {costs[0]} / {costs[1]}.")


def three_questions():
    # x, y, three private data bits, then eight public signs.
    p = Program(13)
    f = p.four_clauses(5, 0, 1)
    plan = p.plan([p.both(f, j) for j in range(2, 5)], regular=True)

    def answer(x):
        hit = four_clauses(x[5:], *x[:2])
        return tuple(hit & u for u in x[2:5])

    cases = list(words(p.n))
    rows, _ = simulate(plan, cases, 3, answer, 127)
    images = {s: set() for s in words(8)}
    for x, row in zip(cases, rows):
        images[x[5:]].add(row)
    totals = Counter()
    for signs, image in images.items():
        feasible = any(four_clauses(signs, *z) for z in words(2))
        assert image == (set(words(3)) if feasible else {(0, 0, 0)})
        totals[bits_for(len(image))] += 1
    assert plan.ports == len(plan.triples) == 14580
    assert totals == Counter({3: 232, 0: 24})
    print("Three questions:", plan.ports, "ports and lessons,", 3 * len(rows), "omission replays.")
    print("Counts by retained bits:", sorted(totals.items()))
    return plan


def vector_tables():
    total = 0
    for i, table in enumerate(product(range(4), repeat=4)):
        p = Program(2)
        outputs = []
        for j in range(2):
            # Forbid exactly the rows where the requested coordinate is zero.
            clauses = [tuple(-k if b else k for k, b in enumerate(x, 1))
                       for x, y in zip(words(2), table) if not ((y >> j) & 1)]
            outputs.append(p.cnf(clauses))
        plan = p.plan(outputs, regular=i % 29 == 0)

        def answer(x):
            z = table[value(x)]
            return z & 1, z >> 1

        rows, _ = simulate(plan, list(words(2)), 2, answer, int(i % 37 == 0))
        assert len(set(rows)) == len(set(table))
        total += 2 * len(rows)
    print("All 256 functions from two bits to two bits:", total, "answers.")


def gaps():
    tests = total = 0
    for n in (1, 2, 3):
        clauses = {(s * i,) for i in range(1, n + 1) for s in (-1, 1)}
        clauses.update(tuple(i * s for i, s in enumerate(row, 1))
                       for row in product((-1, 1), repeat=n))
        formulas = [(), ((),), ((1, -1),), ((1, 1),)] + list(combinations(sorted(clauses), 2))
        for formula in formulas:
            for r in (1, 2, 4):
                p = Program(n + r)
                f = p.cnf(formula)
                plan = p.plan([p.both(f, n + j) for j in range(r)], regular=tests % 31 == 0)

                def answer(x):
                    return tuple(satisfied(formula, x[:n]) & bit for bit in x[n:])

                rows, _ = simulate(plan, list(words(n + r)), r, answer, int(tests % 97 == 0))
                feasible = any(satisfied(formula, x) for x in words(n))
                assert len(set(rows)) == (1 << r if feasible else 1)
                tests += 1
                total += r * len(rows)
    print("Zero or r retained bits:", tests, "compilations,", total, "answers.")


def projected():
    total = 0
    for relation in words(4):
        # a, b, d, selector. Both projected thresholds for m = 1.
        for k in (0, 1):
            p = Program(4)
            terms = [(1 - 2 * u, 2 - 4 * v) for u, v in words(2) if not relation[2 * u + v]]
            yes = p.both(3, p.cnf(terms))
            second = p.either(p.both(yes, 0), p.both(p.nor(yes), 2 if k == 0 else p.zero()))
            plan = p.plan([yes, second])

            def answer(x):
                a, b, d, select = x
                if select and relation[2 * a + b]:
                    return 1, a
                return 0, d if k == 0 else 0

            rows, _ = simulate(plan, list(words(4)), 2, answer)
            count = sum(any(relation[2 * u + v] for v in range(2)) for u in range(2))
            assert len(set(rows)) == 2 - k + count
            assert (bits_for(len(set(rows))) > 1) == (count > k)
            total += 1
    print("Projected counting:", total, "relation/threshold pairs.")


def edge_cases():
    # Repeated outputs, direct input, shared operands and an unused input.
    p = Program(3)
    wire = p.nor(0, 0)
    plan = p.plan([1, wire, 1], regular=True)
    simulate(plan, list(words(3)), 3, lambda x: (x[1], 1 - x[0], x[1]), 1)
    assert exact_widths((0,)) == (1,) and bits_for(1) == 0
    assert exact_widths((1, 1, 1, 1)) == (1, 1, 1)
    print("Constant tables, repeated wires and unused inputs checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", help="Save the three-question schedule as JSON")
    args = parser.parse_args()
    edge_cases()
    fixed_layout()
    other_formulas()
    order_effect()
    example = three_questions()
    vector_tables()
    gaps()
    projected()
    if args.export:
        with open(args.export, "w", encoding="utf-8") as file:
            json.dump(dict(vars(example), questions=3), file, separators=(",", ":"))
            file.write("\n")
    print("All memory checks passed.")
