"""Finite checks for the one-gate gap, the polynomial extension and the host control."""

from clock import Circuit, Plan
from controls import check_fibers, check_permanent, check_pfaffian


def bit(x, j):
    return (x >> j) & 1


def columns(k):
    """Bit-sliced truth table of k free bits in increasing integer order."""
    mask = (1 << (1 << k)) - 1
    inputs = []
    for j in range(k):
        one_run = (1 << (1 << j)) - 1
        inputs.append(mask // (one_run + 2) * (one_run + 1))
    return mask, inputs


def inverter():
    rows = 0
    for m in range(1, 11):
        n = (1 << m) - 1
        c = Circuit(n)
        outputs = c.invert_prefix(list(range(2, n + 2)))
        assert c.negations == m and len(c.gates) - m < 4 * n
        mask = (1 << (n + 1)) - 1
        inputs = [mask ^ ((1 << i) - 1) for i in range(1, n + 1)]
        values = c.run(inputs, mask)
        assert [values[i] for i in outputs] == [mask ^ v for v in inputs]
        rows += n + 1
    print(f"Prefix inverter: {rows} rows through 1023 inputs, exact NOT count at each length")


def whole_cube():
    plan = Plan(1)
    n = plan.n
    c, out = plan.build()
    mask, inputs = columns(n)
    result = c.run(inputs, mask)[out]
    top = (1 << n) - 1
    rows = range(top + 1)
    marked, forward, backward = set(), {0}, {top}
    drops = [0] * len(rows)
    for x in rows:
        t = 0
        for op, wires in plan.slots:
            used = sum(bit(x, i) for i in wires)
            if used < (2 if op == "and" else 1):
                break
            t += 1
        expected = t % 2 == 0
        if t == x.bit_count() and t in plan.left + [plan.last]:
            a, b, d, e = (bit(x, pair[1]) for pair in plan.data)
            equal = (a, b) == (d, e)
            expected = equal if t == plan.last else not equal
        assert bit(result, x) == expected
        if expected != x.bit_count() % 2:
            marked.add(x)
        if x:
            prev = [x ^ (1 << i) for i in range(n) if bit(x, i)]
            drops[x] = max(drops[y] + (bit(result, y) > expected) for y in prev)
            if x in marked and forward.intersection(prev):
                forward.add(x)
    for x in reversed(rows):
        if x in marked and any(x | (1 << i) in backward for i in range(n) if not bit(x, i)):
            backward.add(x)
    assert not forward & backward and drops[-1] == plan.M - 1
    for label in range(16):
        data = [bit(label, i) for i in range(plan.raw)]
        state = plan.ordered_inputs(plan.M, data, [0], 1)
        x = sum(v << i for i, v in enumerate(state))
        distinct = (label & 3) != label >> 2
        assert (x in forward) == distinct and (x in backward) != distinct
    print(f"w=1: all {len(rows)} inputs, {len(c.gates)} gates, {c.negations} NOTs,"
          f" maximum drops {drops[-1]}, minimum NOTs {drops[-1].bit_length()}")


def ordered():
    plan = Plan(2)
    c, out = plan.build()
    mask, inputs = columns(plan.raw)
    unique = [bytearray((mask.bit_length() + 7) // 8) for _ in range(plan.h)]
    count = 0
    for x in range(1 << plan.raw):
        words = [(x >> (j * plan.width)) & 15 for j in range(plan.h)]
        count += len(set(words)) == plan.h
        for i, word in enumerate(words):
            if words.count(word) == 1:
                unique[i][x // 8] |= 1 << (x % 8)
    unique = [int.from_bytes(a, "little") for a in unique]
    past = future = 0
    for i in range(plan.h):
        index = [mask * bit(i, j) for j in range(plan.w)]
        reaches = extends = mask
        for t in range(plan.n + 1):
            state = plan.ordered_inputs(t, inputs, index, mask)
            value = c.run(state, mask)[out]
            expected = 0 if t % 2 else mask
            if t in plan.left:
                expected = unique[plan.left.index(t)]
            if t == plan.last:
                expected = mask ^ unique[i]
            assert value == expected
            marked = value if t % 2 == 0 else mask ^ value
            if t <= plan.M:
                reaches &= marked
            if t >= plan.M:
                extends &= marked
        past |= reaches
        future |= extends
    assert past == mask ^ future and past.bit_count() == count
    print(f"w=2: all {1 << plan.raw} lists at {plan.n + 1} stages and {plan.h} indices,"
          f" {count} past, {future.bit_count()} future")
    for w in range(1, 9):
        plan = Plan(w)
        c, _ = plan.build()
        assert c.negations == plan.n.bit_length() and len(c.gates) <= 32 * plan.n
    print("Circuit construction: m NOTs and at most 32n total gates for w=1 through 8")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    inverter()
    whole_cube()
    ordered()
    check_permanent()
    check_pfaffian()
    check_fibers()
