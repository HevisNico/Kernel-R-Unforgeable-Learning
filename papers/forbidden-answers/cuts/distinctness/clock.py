"""A linear AND/OR/NOT circuit with a clock shared by the two list tests."""

from itertools import accumulate


class Circuit:
    """Wire numbers 0,1 are constants. Input i uses wire i+2."""

    def __init__(self, n):
        self.n = n
        self.gates = []
        self.negations = 0

    def gate(self, op, x, y=0):
        self.gates.append((op, x, y))
        self.negations += op == "not"
        return self.n + 1 + len(self.gates)

    def both(self, x, y):
        return self.gate("and", x, y)

    def either(self, x, y):
        return self.gate("or", x, y)

    def combine(self, op, wires):
        it = iter(wires)
        value = next(it)
        for wire in it:
            value = op(value, wire)
        return value

    def run(self, inputs, mask):
        """One independent input per bit of each wire."""
        assert len(inputs) == self.n
        values = [0, mask, *inputs]
        for op, i, j in self.gates:
            if op == "and":
                values.append(values[i] & values[j])
            elif op == "or":
                values.append(values[i] | values[j])
            else:
                assert op == "not"
                values.append(mask ^ values[i])
        return values

    def invert_prefix(self, flags):
        """Invert 1^t 0^(2^m-1-t) with m NOTs and fewer than 4 * len(flags) binary gates."""
        if not flags:
            return []
        mid = len(flags) // 2
        assert len(flags) == 2 * mid + 1
        low = self.gate("not", flags[mid])
        folded = [self.either(b, self.both(a, low))
                  for a, b in zip(flags[:mid], flags[mid + 1:])]
        inv = self.invert_prefix(folded)
        return [self.both(low, v) for v in inv] + [low] + [self.either(low, v) for v in inv]


class Plan:
    def __init__(self, w):
        assert w >= 1
        self.w = w
        self.h = h = 1 << w
        self.width = b = 2 * w
        self.raw = N = h * b
        self.M = M = 1 << (N + 2 * h - 1).bit_length()
        self.n = 2 * M - 1
        self.start = M - 2 * h
        self.last = M + w + w % 2

        # Each pair is tested first by OR (choose), later by AND (erase).
        # A slot is (operation, tuple of physical input indices).
        cursor = iter(range(self.n))
        self.slots = []

        def single(length):
            assert length >= 0
            self.slots.extend(("bit", (next(cursor),)) for _ in range(length))

        def choose(length):
            pairs = [(next(cursor), next(cursor)) for _ in range(length)]
            self.slots.extend(("or", pair) for pair in pairs)
            return pairs

        single(self.start - N)
        self.data = choose(N)
        single(2 * h)
        self.index = choose(w)
        single(w % 2)
        self.slots.extend(("and", p) for p in self.index + self.data)
        single(M - 1 - N - 2 * w - w % 2)
        assert len(self.slots) == self.n and next(cursor, None) is None
        self.left = [self.start + 2 * i for i in range(h)]
        assert all(t % 2 == 0 for t in self.left + [self.last])

    def build(self):
        c = Circuit(self.n)
        AND, OR = c.both, c.either
        flags = []
        for op, wires in self.slots:
            x = [i + 2 for i in wires]
            flags.append(x[0] if op == "bit" else c.gate(op, *x))
        prefix = list(accumulate(flags, AND))
        inverted = c.invert_prefix(prefix)
        stage = [AND(a, b) for a, b in zip([1] + prefix, inverted + [1])]
        suffix = list(reversed(list(accumulate(reversed(flags), OR)))) + [0]
        checkpoints = set(self.left + [self.last])
        skip = c.combine(OR, (stage[t] for t in range(0, self.n, 2)
                              if t not in checkpoints))
        unordered = c.combine(OR, (AND(stage[t], suffix[t + 1]) for t in checkpoints))

        # Select a pivot from the stage on the left or from a witness on the right.
        right = stage[self.last]
        pivot = []
        for i in range(self.h):
            same = c.combine(AND, (pair[(i >> j) & 1] + 2 for j, pair in enumerate(self.index)))
            pivot.append(OR(stage[self.left[i]], AND(right, same)))

        def data(i, j, v):
            return self.data[i * self.width + j][v] + 2

        selected = [[c.combine(OR, (AND(pivot[i], data(i, j, v)) for i in range(self.h)))
                     for v in (0, 1)] for j in range(self.width)]
        before = list(accumulate(pivot, OR, initial=0))
        after = list(reversed(list(accumulate(reversed(pivot), OR, initial=0))))
        unique, repeated = [], []
        for i in range(self.h):
            equal, different = [], []
            for j, (a, b) in enumerate(selected):
                u, v = data(i, j, 0), data(i, j, 1)
                equal.append(OR(AND(a, u), AND(b, v)))
                different.append(OR(AND(a, v), AND(b, u)))
            unique.append(OR(pivot[i], c.combine(OR, different)))
            other = OR(before[i], after[i + 1])
            repeated.append(AND(other, c.combine(AND, equal)))
        left = c.combine(OR, (stage[t] for t in self.left))
        accept = c.combine(OR, [skip, unordered, AND(left, c.combine(AND, unique)),
                                AND(right, c.combine(OR, repeated))])
        assert c.negations == self.n.bit_length()
        return c, accept

    def ordered_inputs(self, t, data, index, mask):
        """Pack the state after t steps, using ordinary bits for data and index."""
        values = [0] * self.n
        words = dict(zip(self.data + self.index, data + index, strict=True))
        for op, wires in self.slots[:t]:
            if op == "or":
                values[wires[0]], values[wires[1]] = mask ^ words[wires], words[wires]
            else:
                for i in wires:
                    values[i] = mask
        return values
