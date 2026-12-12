"""Independent truth tables and exhaustive small checks. Run with python3 check.py."""
from collections import Counter
from itertools import product, permutations, combinations
import random

from replay import Circuit, compile_replay, from_cnf, grid, regularize, run


def words(n):
    return product((0, 1), repeat=n)


def check_connected_regular(plan):
    plan.check_shape()
    deg = Counter(v for e in plan.triples for v in e)
    assert set(deg.values()) == {3}
    adj = [set() for _ in range(plan.ports)]
    for e in plan.triples:
        for i in e:
            adj[i].update(e)
    todo, seen = [0], {0}
    while todo:
        for v in adj[todo.pop()] - seen:
            seen.add(v)
            todo.append(v)
    assert len(seen) == plan.ports


def check_degree_two():
    # All choices of the unordered pair (A,B) of distinct triples on six ports.
    # A full factual state requires both blocked lessons to avoid sharing a port
    # when each port occurs at most twice. Also test their commutation directly.
    triples = list(combinations(range(6), 3))
    total, valid, tests, missing = 0, 0, 0, 0
    for a, b in combinations(triples, 2):
        remaining = [e for e in triples if e not in (a, b)]
        for t, u in combinations(remaining, 2):
            if max(Counter(t + u + a + b).values()) > 2:
                continue
            for first, last in ((t, u), (u, t)):
                total += 1
                w, d = run((first, a, b, last))
                if d[1] or d[2]:
                    continue
                if len(w) < 6:
                    if run((a,b,last))[0] != run((b,a,last))[0]:
                        missing += 1
                    continue
                valid += 1
                assert not set(a).intersection(b)
                for x in words(6):
                    state = tuple(i for i, bit in enumerate(x) if bit)
                    assert run((state, a, b))[0] == run((state, b, a))[0]
                    tests += 1
    assert valid and missing
    print(f"Degree <= 2, four distinct triples, slots T,(A,B),U: {total} orders up to the swap.")
    print(f"Full with both blocked: {valid}. Commutations checked: {tests}.")
    print(f"Nonfull, both blocked, deletion differs after a swap: {missing}.")


def check_grid():
    p = grid()
    p.check_shape()
    full = frozenset(range(9))
    _, fixed = run(p.ordered([1]))
    for x in (1, 0):
        w, d = run(p.ordered([x]))
        z, e = run(p.ordered([x], True))
        assert w == full and d == fixed
        assert z == (w if x else w - set(p.read))
        print(f"Grid x={x}. Writers: {show(d)}. Omit 012: {show(e)}. Empty: {sorted(w-z)}.")
    # Free orders are a separate experiment, with the same per-slot trace.
    counts = Counter()
    for order in permutations(p.triples):
        w, d = run(order)
        if d == fixed:
            assert order[0] == p.triples[0]
            z, _ = run(order[1:])
            counts[z == w] += 1
    assert counts == Counter({True: 72, False: 48})
    print(f"Free orders with exactly this trace: {sum(counts.values())}. "
          f"Full replay: {counts[True]}. Incomplete: {counts[False]}.")
    checks = 0
    for k in range(2, 9):
        ring = grid(k)
        check_connected_regular(ring)
        _, trace = run(ring.ordered([1]*k))
        signatures = set()
        for x in words(k):
            ordered = ring.ordered(x)
            w, delta = run(ordered)
            assert trace == delta and len(w) == 9*k
            signature = []
            for j in range(k):
                t = 8*j
                z, _ = run(ordered[:t] + ordered[t+1:])
                assert w-z == (set() if x[j] else {9*j+p for p in (2,3,7)})
                signature.append(int(w == z))
                checks += 1
            assert tuple(signature) == x
            signatures.add(tuple(signature))
        assert len(signatures) == 2**k
    print(f"Connected rings k=2..8. {checks} exact deletion queries checked.")


def show(trace):
    return ' '.join(''.join(map(str, sorted(t))) for t in trace if t)


def verify(plan, cases):
    plan.check_shape()
    fixed = None
    good = 0
    for x, expected in cases:
        order = plan.ordered(x)
        w, trace = run(order)
        if fixed is None:
            fixed = trace
        assert w == frozenset(range(plan.ports))
        assert trace == fixed
        assert all(not trace[j] and not trace[j+1] for j in plan.pairs)
        z, _ = run(order[1:])
        assert z == (w if expected else w.difference(plan.read))
        good += int(z == w)
    return good


def table_cnf(n, mask):
    # A clause forbids exactly one false input of the desired table.
    return [tuple(-i if bit else i for i, bit in enumerate(x, 1))
            for j, x in enumerate(words(n)) if not (mask >> j) & 1]


def check_tables():
    functions = cases = regular = 0
    for n in range(1, 4):
        for mask in range(1 << (1 << n)):
            c = from_cnf(n, table_cnf(n, mask))
            plan = compile_replay(c)
            inputs = [(x, (mask >> j) & 1) for j, x in enumerate(words(n))]
            assert verify(plan, inputs) == mask.bit_count()
            if n <= 2 or mask in (0, 1, 0x69, 0x96, 0xff):
                padded = regularize(plan)
                check_connected_regular(padded)
                assert verify(padded, inputs) == mask.bit_count()
                regular += len(inputs)
            functions += 1
            cases += len(inputs)
    print(f"All truth tables for 1, 2, 3 variables: {functions}. Assignments: {cases}.")
    print(f"Assignments rechecked with connected regular padding: {regular}.")


def check_dags():
    rng = random.Random(962)
    count = 0
    for n in range(1, 7):
        for _ in range(12):
            m = rng.randrange(1, 40)
            gates = tuple(tuple(rng.randrange(n+i) for _ in range(rng.choice((1,2))))
                          for i in range(m))
            c = Circuit(n, gates, rng.randrange(n+m))
            plan = compile_replay(c)
            verify(plan, [(x, c.evaluate(x)) for x in words(n)])
            count += 2**n
    print(f"Random circuits, including shared wires and unused gates: 72. Assignments: {count}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check_grid()
    check_degree_two()
    check_tables()
    check_dags()
    print("All checks passed.")
