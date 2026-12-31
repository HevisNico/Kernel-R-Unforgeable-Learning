"""Finite tests for recursive-timing. All arithmetic and comparisons are exact."""

from functools import cache
from itertools import product
from math import comb


@cache
def words(n):
    if n == 1:
        return ("0",)
    return tuple("1" + x + y for j in range(1, n)
                 for x in words(j) for y in words(n - j))


def encode(w):
    # A reduced dyadic rational stored as numerator and denominator exponent.
    return (2 * int(w, 2) + 1, len(w) + 1)


def join(left, right):
    # Restriction of the dyadic center-plateau join to reachable centers.
    # Its two operands are scalar dyadics, with no external size input.
    x, j = left
    y, k = right
    return ((1 << (j - 1)) + (x >> 1)) * (1 << k) + y, j + k


def rebuild(gaps):
    """The parser consumes intervals only. None denotes a pending left child."""
    stack = []
    for gap in gaps:
        if gap == 2:
            stack.append(None)
            continue
        assert gap == 1
        x = encode("0")
        while stack and stack[-1] is not None:
            x = join(stack.pop(), x)
        if not stack:
            return x
        stack[-1] = x
    raise ValueError("unfinished grouping")


def read(state):
    """Generate a stream of waits by doubling. The parser chooses when to stop."""
    num, power = state
    denom = 1 << power
    while True:
        bit, num = divmod(2 * num, denom)
        yield 1 + bit


def regeneration(w):
    start = encode(w)
    current = start
    for _ in range(3):
        observed = []

        def observe():
            for gap in read(current):
                observed.append(gap)
                yield gap

        current = rebuild(observe())
        assert current == start
        assert "".join(str(g - 1) for g in observed) == w
        assert sum(observed) == 3 * w.count("0") - 2


def depth_with_unknown_start(group):
    # Across all cyclic phases, compare only different histories. A longest
    # common prefix between distinct labels occurs at a change in sorted order.
    size = max(map(len, group))
    limit = 2 * size + 1
    rows = []
    for w in group:
        stream = w * (2 + limit // len(w))
        for i in range(len(w)):
            rows.append((stream[i:i + limit], w))
    rows.sort()
    result = 0
    for (x, a), (y, b) in zip(rows, rows[1:]):
        if a != b:
            assert x != y
            result = max(result, 1 + next(j for j in range(limit) if x[j] != y[j]))
    return result


def alternating_cost(w):
    # Width under the symmetric repeat-3/4 chain is 3**repeats/(2*4**(m-1)).
    return sum(a == b for a, b in zip(w, w[1:]))


def balanced_test():
    minima = [1]
    for j in range(1, 9):
        b = min(3 ** alternating_cost(w)
                for w in product("01", repeat=2*j) if w.count("0") == j)
        assert b == 1
        minima.append(b)
        for i in range(1, j):
            # For these numerators the lower and upper product bounds with D=2
            # reduce to 1/2 <= b_j / (b_i b_(j-i)) <= 8.
            prod = minima[i] * minima[j-i]
            assert prod <= 2*b <= 16*prod
        assert min(alternating_cost(w) for w in words(j + 1)) == 1
    print("Balanced minima and alternating tree examples checked through 16 balanced bits")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    group = []
    counts = 0
    print("leaves  histories  aligned  no-start  no-start-size-bound")
    for n in range(1, 11):
        row = words(n)
        group.extend(row)
        assert len(row) == len(set(row)) == comb(2*n - 2, n - 1) // n
        for w in row:
            regeneration(w)
        m = 2*n - 1
        prefix_counts = [len({w[:t] for w in row}) for t in range(m)]
        assert prefix_counts == [comb(t, t // 2) - comb(t, n) for t in range(m)]
        counts += m
        aligned = prefix_counts.index(len(row))
        fixed = depth_with_unknown_start(row)
        bounded = depth_with_unknown_start(group)
        assert aligned == max(0, 2*n - 4)
        assert fixed == (2*n - 2 if n >= 3 else 0)
        assert bounded == (4*n - 5 if n >= 2 else 0)
        print(f"{n:6}  {len(row):9}  {aligned:7}  {fixed:8}  {bounded:19}")
    assert len(set(group)) == len(group)
    print(f"{len(group)} histories, {3 * len(group)} feedback passes, {counts} prefix counts")
    x, y = map(encode, ("11000", "10100"))
    assert x != y and [rebuild(read(z)) for z in (y, x)] == [y, x]
    assert [rebuild(iter([2, 1, 2, 1, 1])) for _ in (x, y)] == [y, y]
    print("Root swap and forced common grouping checked")
    balanced_test()


if __name__ == "__main__":
    main()
