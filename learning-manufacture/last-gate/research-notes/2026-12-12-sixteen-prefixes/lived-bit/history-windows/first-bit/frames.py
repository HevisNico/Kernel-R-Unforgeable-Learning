"""Public exact-one compiler for two rotating frames. Standard library only.

A colour is a tuple of three positive Boolean IDs. A row is a tuple of
two or three signed IDs, exactly one of whose literals must be true.
The integer value of a colour is the index of its unique true entry.
"""


class System:
    def __init__(self):
        self.rows = []
        self.owner = {}  # Boolean ID -> stage

    @property
    def n(self):
        return len(self.owner)

    def triple(self, side):
        result = tuple(range(self.n + 1, self.n + 4))
        for v in result:
            self.owner[v] = side
        return result

    def colour(self, side):
        value = self.triple(side)
        self.rows.append(value)
        return value

    def identify(self, a, b, delta=0, sign=1):
        """Require a = sign * b + delta, without introducing any bit."""
        assert sign in (1, -1) and set(a).isdisjoint(b)
        for c in range(3):
            self.rows.append((a[c], -b[(sign * (c - delta)) % 3]))

    def avoid(self, a, b, delta):
        """Require a - b != delta. The three slack bits rotate as one colour."""
        side = self.owner[a[0]]
        assert self.owner[b[0]] == side and set(a).isdisjoint(b)
        slack = self.triple(side)
        for c in range(3):
            self.rows.append((a[c], b[(c - delta) % 3], slack[c]))
        return slack

    def close(self, a, b):
        """Set the second origin to the first output and reflect the last link."""
        self.identify(b.u, a.out)
        self.identify(a.u, b.out, sign=-1)
        assert all(len(r) in (2, 3) and len({abs(x) for x in r}) == len(r)
                   for r in self.rows)


class Stage:
    def __init__(self, system, side):
        self.net = system
        self.side = side
        self.u = self.new()

    def new(self):
        return self.net.colour(self.side)

    def bit(self, public=None):
        """Free Boolean wire, or a wire fixed relative to the origin by a public bit."""
        x = self.new()
        self.net.avoid(self.u, x, 1)
        if public is not None:
            assert public in (0, 1)
            self.net.identify(x, self.u, public)
        return x

    def negate(self, x):
        out = self.bit()
        self.net.avoid(x, out, 0)
        return out

    def conjunction(self, x, y):
        out, helper = self.bit(), self.new()
        avoid = self.net.avoid
        avoid(x, out, 2)
        avoid(y, out, 2)
        avoid(x, helper, 1)
        avoid(y, helper, 2)
        avoid(out, helper, 2)
        return out

    def require(self, x):
        self.net.identify(x, self.u, 1)

    def emit(self, p, q):
        """p = [a != 0] and q = [a == 2]. Return the colour u+a."""
        z, r, s = self.new(), self.new(), self.new()
        avoid = self.net.avoid
        # The bit constructors have already excluded u-p = 1 and u-q = 1.
        for x, y, d in ((self.u, r, 2), (self.u, s, 1), (p, q, 2),
                        (p, z, 1), (p, s, 2), (q, z, 1), (q, r, 1),
                        (z, r, 2), (z, s, 1), (r, s, 1)):
            avoid(x, y, d)
        self.out = z
        return z


def models(system, pins=()):
    """Independent exact-one search with unit propagation. Exponential in general."""
    rows = system.rows
    affected = [[] for _ in range(system.n + 1)]
    for i, row in enumerate(rows):
        for x in row:
            affected[abs(x)].append(i)

    def visit(values, pending):
        while pending:
            x = pending.pop()
            v = abs(x)
            if values[v] is not None:
                if values[v] != (x > 0):
                    return
                continue
            values[v] = int(x > 0)
            for i in affected[v]:
                free = []
                hits = 0
                for y in rows[i]:
                    val = values[abs(y)]
                    if val is None:
                        free.append(y)
                    elif val == (y > 0):
                        hits += 1
                if hits > 1 or (not hits and not free):
                    return
                if hits:
                    pending.extend(-y for y in free)
                elif len(free) == 1:
                    pending.append(free[0])
        if None not in values:
            assert all(sum(values[abs(t)] == (t > 0) for t in r) == 1 for r in rows)
            yield tuple(values)
        else:
            v = values.index(None)
            for x in (-v, v):
                yield from visit(values.copy(), [x])

    yield from visit([0] + [None] * system.n, list(pins))


def read(word, colour):
    bits = tuple(word[v] for v in colour)
    assert sum(bits) == 1
    return bits.index(1)


def example(left, right, mode='unique'):
    """Require a witness bit w = x AND y and emit x+w on each side.

    In free mode allow either w on the first side, using a fixed valid
    output there. In impossible mode contradict the first witness.
    """
    net = System()
    stages = []
    for side, (x, y) in enumerate((left, right)):
        block = Stage(net, side)
        a, b, w = block.bit(x), block.bit(y), block.bit()
        gate = block.conjunction(a, b)
        if side or mode != 'free':
            net.identify(w, gate)
        if not side and mode == 'impossible':
            net.identify(w, block.negate(gate))
        block.emit(a, gate if not side and mode == 'free' else w)
        stages.append(block)
    net.close(*stages)
    return net, stages


def challenge_board(verifier, r, s):
    """Compile the two public inner products for a unique-witness verifier.

    verifier(stage) creates the local gates, requires acceptance and returns
    a list of Boolean witness wires. One fresh copy per coefficient avoids
    a modular arithmetic gate. The last trit multiplies the constant one.
    """
    assert len(r) == len(s) and len(r) > 1
    net = System()
    starts = []
    ends = []
    for side, coefficients in enumerate((r, s)):
        part = [Stage(net, side) for _ in coefficients[:-1]]
        # Equality to the old origin means a zero increment. Keep a
        # distinct output colour to avoid aliasing the two sides.
        final = net.colour(side)
        for i, block in enumerate(part):
            witness = verifier(block)
            assert len(witness) == len(part)
            bit = witness[i]
            neg = block.negate(bit)
            source, delta = ((block.u, 0), (bit, 0), (neg, -1))[coefficients[i]]
            if i + 1 == len(part):
                net.identify(final, source, delta + coefficients[-1])
            else:
                net.identify(part[i+1].u, source, delta)
        starts.append(part[0].u)
        ends.append(final)
    net.identify(starts[1], ends[0])
    net.identify(starts[0], ends[1], sign=-1)
    return net, starts
