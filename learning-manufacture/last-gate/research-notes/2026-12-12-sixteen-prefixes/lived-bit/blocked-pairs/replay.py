"""One omitted lesson in the t = 1 greedy learner. Python 3.10+.

Inputs are the orientations of disjoint consecutive pairs of *positions*.
x[i] = 1 puts A_i before B_i. All lesson sets are public.
"""
from collections import Counter, deque
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Circuit:
    """Inputs 0..n-1 followed by gates in topological order. Unary NOR is NOT."""

    n: int
    gates: tuple[tuple[int, ...], ...]
    out: int

    def __post_init__(self):
        assert self.n >= 1 and 0 <= self.out < self.n + len(self.gates)
        for k, g in enumerate(self.gates, self.n):
            assert 1 <= len(g) <= 2 and all(0 <= j < k for j in g)

    def evaluate(self, x):
        assert len(x) == self.n
        values = list(x)
        for g in self.gates:
            values.append(int(not any(values[j] for j in g)))
        return int(values[self.out])


def from_cnf(n, clauses):
    """Signed one-based literals. Includes the empty formula and empty clause."""
    gates = []

    def nor(*args):
        gates.append(tuple(args))
        return n + len(gates) - 1

    def neg(a):
        return nor(a)

    def disjunction(terms):
        it = iter(terms)
        a = next(it, None)
        if a is None:
            return nor(0, neg(0))
        for b in it:
            a = neg(nor(a, b))
        return a

    def literal(k):
        assert 1 <= abs(k) <= n
        return k - 1 if k > 0 else neg(-k - 1)

    fail = disjunction(neg(disjunction(literal(k) for k in c)) for c in clauses)
    out = neg(fail)
    return Circuit(n, tuple(gates), out)


@dataclass(frozen=True)
class Schedule:
    triples: tuple[tuple[int, int, int], ...]
    pairs: tuple[int, ...]       # starting offsets of the A,B pairs
    ports: int
    read: tuple[int, int, int]

    def ordered(self, x, omit=False):
        assert len(self.pairs) == len(x)
        order = list(self.triples)
        for i, bit in zip(self.pairs, x):
            if not bit:
                order[i], order[i + 1] = order[i + 1], order[i]
        return order[int(omit):]

    def check_shape(self):
        edges = self.triples
        assert len(set(self.read)) == 3 and set(self.read) <= set(range(self.ports))
        assert list(self.pairs) == sorted(self.pairs)
        assert all(0 < i < len(edges) - 1 for i in self.pairs)
        assert all(j >= i + 2 for i, j in zip(self.pairs, self.pairs[1:]))
        deg = Counter(p for e in edges for p in e)
        assert set(deg) == set(range(self.ports)) and max(deg.values()) <= 3
        seen = set()
        for e in edges:
            assert len(set(e)) == 3
            for pair in combinations(sorted(e), 2):
                assert pair not in seen, "two lessons share two ports"
                seen.add(pair)
        for i in self.pairs:
            assert len(set(edges[i]) & set(edges[i + 1])) == 1
        return max(deg.values())


def run(order):
    """Plain set implementation of M2.kept/final. Slot delta determines the full trace."""
    w, delta = set(), []
    for lesson in order:
        if w.isdisjoint(lesson):
            w.update(lesson)
            delta.append(frozenset(lesson))
        else:
            delta.append(frozenset())
    return frozenset(w), tuple(delta)


class Builder:
    def __init__(self):
        self.p = 0
        self.edges = []
        self.swaps = []

    def fresh(self, count=3):
        self.p += count
        return tuple(range(self.p - count, self.p))

    def put(self, *edge):
        self.edges.append(tuple(edge))

    def invert_one(self, a):
        b, c = self.fresh(2)
        self.put(a, b, c)
        return b, c

    def masks(self, n):
        # The first triple T is the only lesson omitted from the other run.
        queue = deque(self.fresh())
        self.put(*queue)
        for _ in range(n):
            for z in self.invert_one(queue.popleft()):
                queue.extend(self.invert_one(z))
        return iter(queue)  # 3n + 3 copies of the mode

    def fork_not(self, xs):
        ys, zs = self.fresh(), self.fresh()
        for a, b, c in zip(xs, ys, zs):
            self.put(a, b, c)
        return ys, zs

    def neg(self, xs):
        ys, spare = self.fork_not(xs)
        self.put(*spare)
        return ys

    def split(self, xs):
        ys, zs = self.fork_not(xs)
        return self.neg(ys), self.neg(zs)

    def copies(self, xs, count):
        if not count:
            self.put(*xs)
            return []
        pool = deque([xs])
        for _ in range(count - 1):
            pool.extend(self.split(pool.popleft()))
        return list(pool)

    def nor(self, xs, ys):
        zs = self.fresh()
        for a, b, c in zip(xs, ys, zs):
            self.put(a, b, c)
        # Inputs can be mixed across operands, never within one bundle.
        self.put(*xs)
        self.put(*ys)
        return zs

    def read_pair(self, m, n, o):
        a, c, b, d = self.fresh(4)
        self.swaps.append(len(self.edges))
        self.put(m, a, c)                  # A_i
        self.put(m, b, d)                  # B_i
        s, t = self.invert_one(n)
        g, h = self.invert_one(o)
        self.put(a, s, g)
        self.put(c, t, h)
        u, v = self.invert_one(b)
        w, y = self.invert_one(d)
        self.put(c, v, y)
        return self.neg(self.neg((a, u, w)))

    def build(self, circuit):
        n = circuit.n
        masks = self.masks(n)
        uses = Counter(j for gate in circuit.gates for j in gate)
        uses[circuit.out] += 1
        pools = []
        for i in range(n):
            bundle = self.read_pair(next(masks), next(masks), next(masks))
            pools.append(self.copies(bundle, uses[i]))
        mode = self.neg(self.neg(tuple(masks)))
        for k, gate in enumerate(circuit.gates, n):
            args = [pools[j].pop() for j in gate]
            bundle = self.neg(*args) if len(args) == 1 else self.nor(*args)
            pools.append(self.copies(bundle, uses[k]))
        result = pools[circuit.out].pop()
        assert not any(pools)
        output = self.neg(self.nor(mode, result))  # mode OR F(x)
        return Schedule(tuple(self.edges), tuple(self.swaps), self.p, output)


def compile_replay(circuit):
    return Builder().build(circuit)



def regularize(plan):
    """Nine copies. Only copy 0 varies or loses the first lesson."""
    p = plan.ports
    edges = [tuple(j*p + a for a in e) for j in range(9) for e in plan.triples]
    degree = Counter(a for e in plan.triples for a in e)
    assert min(degree.values()) == 1
    for a in range(p):
        if degree[a] <= 2:
            for i in range(3):
                edges.append(tuple((3*i+j)*p + a for j in range(3)))
        if degree[a] == 1:
            for j in range(3):
                edges.append(tuple((3*i+j)*p + a for i in range(3)))
    return Schedule(tuple(edges), plan.pairs, 9*p, plan.read)


def grid(k=1):
    """One nine-port example or a connected ring with k independent queries."""
    assert k >= 1
    base = ('012', '036', '048', '147', '258', '156', '345', '678')
    edges = [tuple(9*i+int(p) for p in t) for i in range(k) for t in base]
    if k > 1:
        for i in range(k):
            edges.append((9*i+2, 9*((i+1) % k)+3, 9*((i+2) % k)+7))
    return Schedule(tuple(edges), tuple(8*i+1 for i in range(k)), 9*k, (2, 3, 7))
