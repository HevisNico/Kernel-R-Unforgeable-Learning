"""Boolean cost of one fixed product weight, including the reduction of its exponent."""

from random import Random


class Circuit:
    """Wire numbers 0 and 1 are constants. Each later wire is an input or a gate."""

    def __init__(self, d):
        self.d = d
        self.gates = []

    def op(self, gate, a, b):
        self.gates.append((gate, a, b))
        return 1 + self.d + len(self.gates)

    def evaluate(self, inputs, mask):
        assert len(inputs) == self.d
        value = [0, mask, *inputs]
        for gate, i, j in self.gates:
            value.append(gate(value[i], value[j]))
        return value[-1]

    def add(self, a, b, width):
        """Little-endian sum, truncated to a known sufficient width."""
        out = []
        carry = 0
        for i in range(width):
            x = a[i] if i < len(a) else 0
            y = b[i] if i < len(b) else 0
            t = self.op(int.__xor__, x, y)
            out.append(self.op(int.__xor__, t, carry))
            carry = self.op(int.__or__, self.op(int.__and__, t, carry),
                            self.op(int.__and__, x, y))
        return out

    def count(self, wires):
        if len(wires) <= 1:
            return wires
        half = len(wires) // 2
        return self.add(self.count(wires[:half]), self.count(wires[half:]),
                        len(wires).bit_length())

    def build(self, exponents, table):
        """Return table[sum_i e_i x_i mod L], where L = 2^ell - 1 >= 2d."""
        L = len(table)
        ell = L.bit_length()
        assert L == (1 << ell) - 1 and L >= 2 * self.d
        assert len(exponents) == self.d and all(0 <= e < L for e in exponents)
        buckets = [[] for _ in range(L + 1)]
        for i, exponent in enumerate(exponents):
            buckets[exponent].append(i + 2)

        # Each entry stores the number of input wires, their active count,
        # and the exponent sum relative to the start of this interval.
        layer = [(len(w), self.count(w), []) for w in buckets]
        for j in range(ell):
            next_layer = []
            for (p, x, a), (q, y, b) in zip(layer[::2], layer[1::2]):
                n = p + q
                active = self.add(x, y, n.bit_length())
                width = (n * ((1 << (j + 1)) - 1)).bit_length()
                sums = self.add(a, b, width)
                total = self.add(sums, [0] * j + y, width)
                next_layer.append((n, active, total))
            layer = next_layer
        total = layer[0][2]
        assert len(total) <= 2 * ell

        # Since 2^ell = 1 mod L, fold the high part and the one possible carry.
        folded = self.add(total[:ell], total[ell:], ell + 1)
        residue = self.add(folded[:ell], folded[ell:], ell)
        # Both zero and the all-ones residue must index table[0].
        choices = table + [table[0]]
        for x in residue:
            choices = [self.op(int.__xor__, a, self.op(int.__and__, x, self.op(int.__xor__, a, b)))
                       for a, b in zip(choices[::2], choices[1::2])]
        assert choices == [self.d + 1 + len(self.gates)]


def check_cost():
    rng = Random(260118)
    trials = 0
    sizes = []
    for d in [1, 2, 3, 5, 8, 12, 32, 128, 512, 2048]:
        L = (1 << (2 * d).bit_length()) - 1
        table = [rng.randrange(2) for _ in range(L)]
        seeds = list(range(1 << d)) if d <= 12 else [rng.getrandbits(d) for _ in range(32)]
        seeds += [0, (1 << d) - 1]
        columns = [sum(((z >> j) & 1) << i for i, z in enumerate(seeds)) for j in range(d)]
        mask = (1 << len(seeds)) - 1
        costs = []
        for exps in [[0] * d, [L - 1] * d, [rng.randrange(L) for _ in range(d)]]:
            c = Circuit(d)
            c.build(exps, table)
            out = c.evaluate(columns, mask)
            for i, z in enumerate(seeds):
                index = sum(e for j, e in enumerate(exps) if z >> j & 1) % L
                assert (out >> i) & 1 == table[index]
            trials += len(seeds)
            costs.append(len(c.gates))
        if d >= 32:
            sizes.append((d, max(costs)))
    print(f"Bucket circuit: {trials} evaluations match the direct sum")
    print(f"(d, largest gate count in three layouts): {sizes}")
