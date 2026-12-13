"""A 3-by-3 array of CNFs. Rows and columns may use independent witnesses."""
from dataclasses import dataclass
from itertools import product
from direct import compile_rows
from frames import System, Stage

TRITS = range(3)
CELLS = tuple(product(TRITS, repeat=2))
FALSE = ((),)
TRUE = ()


class Tagged(System):
    def __init__(self):
        super().__init__()
        self.bank = None
        self.tags = {}
        self.relative = {}
        self.avoids = []

    def triple(self, side):
        ids = super().triple(side)
        for c, v in enumerate(ids):
            self.tags[v] = (side, self.bank, ids, c)
        return ids

    def avoid(self, a, b, delta):
        z = super().avoid(a, b, delta)
        self.avoids.append((a, b, delta, z))
        return z

    def track(self, wire, offsets):
        # Counterfactual offsets with all source bits zero. Ignore acceptance.
        self.relative[wire] = tuple(offsets)
        assert len(self.relative[wire]) == 3
        return wire

    def fill_slacks(self):
        for a, b, d, z in self.avoids:
            self.track(z, ((-u-v-d) % 3 for u, v in
                           zip(self.relative[a], self.relative[b], strict=True)))
        assert 3*len(self.relative) == self.n


class Local:
    """Track offsets alongside the rotating gates, without finding a witness."""
    def __init__(self, net, side):
        self.net = net
        self.s = Stage(net, side)
        net.track(self.s.u, (0, 0, 0))
        p = net.track(self.s.bit(), (0, 1, 1))
        self.early = p[0]
        q = net.track(self.s.bit(), (0, 0, 1))
        z = self.s.emit(p, q)
        r, s = net.avoids[-1][:2]
        net.track(z, TRITS)
        net.track(r, (0, 0, 2))
        net.track(s, (0, 1, 0))
        self.flags = (self.neg(p), self.both(p, self.neg(q)), q)

    def neg(self, a):
        return self.net.track(self.s.negate(a), (1-x for x in self.net.relative[a]))

    def both(self, a, b):
        out = self.s.conjunction(a, b)
        helper = self.net.avoids[-1][1]
        xy = list(zip(self.net.relative[a], self.net.relative[b], strict=True))
        self.net.track(helper, (x*(2-y) for x, y in xy))
        return self.net.track(out, (x*y for x, y in xy))

    def all_of(self, bits):
        bits = list(bits)
        if not bits:
            return self.net.track(self.s.bit(1), (1, 1, 1))
        u = bits[0]
        for v in bits[1:]:
            u = self.both(u, v)
        return u

    def any_of(self, bits):
        return self.neg(self.all_of(self.neg(b) for b in bits))

    def source(self, flag):
        u = self.net.track(self.s.bit(), (0, 0, 0))
        self.net.avoid(u, flag, 1)  # u <= flag in relative bits
        return u

    def pinned_bit(self, value):
        # A private copy of the origin keeps the rotating pin local to one packet.
        anchor = self.net.track(self.s.new(), (0, 0, 0))
        self.net.identify(anchor, self.s.u)
        bit = self.net.track(self.s.bit(), (value,)*3)
        self.net.identify(bit, anchor, value)
        return bit

    def product_shift(self, x, y):
        """One packet per vector, field of three elements, 1/(0-2) = 1."""
        a, b = ([self.pinned_bit(int(t == i)) for i in TRITS] for t in (x, y))
        return [self.any_of(self.both(a[i], b[j]) for i, j in CELLS if i*j % 3 == k)
                for k in TRITS]

    def block(self, k, groups, n, free, shift):
        self.net.bank = k
        flag = self.flags[k]
        spare = [self.source(flag) for _ in range(free)]
        word = [self.source(flag) for _ in range(n)]

        def term(i):
            assert 1 <= abs(i) <= n
            x = word[abs(i)-1]
            return x if i > 0 else self.neg(x)

        def evaluate(cnf):
            return self.all_of(self.any_of(term(i) for i in row) for row in cnf)

        def valid(i):
            return self.any_of(evaluate(cnf) for cnf in groups[i])

        if shift is None:
            accept = valid(k)
        else:
            accept = self.any_of(self.both(shift[(k-i) % 3], valid(i)) for i in TRITS)
        # Requiring acceptance introduces no choice of extension.
        failure = self.both(flag, self.neg(accept))
        self.net.identify(failure, self.s.u)
        self.net.bank = None
        return spare[0]


@dataclass
class Grid:
    net: Tagged
    info: object
    spares: dict
    origins: tuple
    early: int

    def transfer(self, bit, shift=(0, 0)):
        """One base-board bit selects a different position on the right."""
        u, v = shift
        k = (2+v) % 3
        c = (2*bit+v-u) % 3
        return 2*(self.spares[1, k][c]-1), 2

    def excluded(self, position, gain):
        """Cells ruled out as the ONLY satisfiable cell. No SAT calls."""
        if position not in self.info.literals or gain not in (2, 3):
            return set(CELLS)
        v = self.info.decode(position, gain)
        side, bank, triple, colour = self.net.tags[abs(v)]
        offsets = self.net.relative[triple]
        bad = set()
        for a, b in CELLS:
            local = (a, b)[side]
            if bank == local:
                continue  # Entire active block treated as unknown.
            origin = (a+b, b-a)[side]
            if ((origin+offsets[local]) % 3 == colour) != (v > 0):
                bad.add((a, b))
        assert len(bad) >= 2
        return bad

    def blind(self):
        # First of the two direct variable groups for each positive literal.
        return [(2*(v-1), 2) for k in TRITS for v in self.spares[0, k]]


def build(matrix, n, free=1, *, labels_only=False, packets=None):
    """Each formula is a tuple of OR clauses on the same n variable names."""
    assert free >= 1 and n >= 0
    net = Tagged()
    spares, stages = {}, []
    for side in (0, 1):
        part = Local(net, side)
        stages.append(part.s)
        if side == 0:
            early = 2*(part.early-1)
        shift = None if packets is None else part.product_shift(*packets[side])
        groups = [[matrix[(j, k) if side else (k, j)] for j in TRITS] for k in TRITS]
        for k in TRITS:
            spares[side, k] = part.block(k, groups, n, free, shift)
    net.close(*stages)
    net.fill_slacks()
    info = compile_rows(net.n, net.rows, labels_only=labels_only)
    return Grid(net, info, spares, tuple(s.u for s in stages), early)
