"""Reference routines for table restriction, parity list decoding and isolation.

The large asymptotic sample budget is given in README.md. For experiments
the caller supplies the basis size and a source of independent random bits.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product

from paths import Label, compile_order, pack, parity


@dataclass(frozen=True)
class Tables:
    width: int
    sizes: tuple
    links: tuple

    def accepts(self, rows):
        return (len(rows) == len(self.sizes)
                and all(0 <= x < n for x, n in zip(rows, self.sizes))
                and all(a[rows[i]] == b[rows[j]] for i, j, a, b in self.links))


def bucket(instance, mask, selector):
    template = compile_order(instance.width, instance.sizes, instance.links, mask)
    pos = selector(template.base)
    return template.labels.get(pos, Label((-1, 'R')))


def candidates(width, sizes, ask, basis_size, getbits):
    """Return possible decodings of all but at most one row, and mark counts.

    ask(mask) returns a Label from one independent sample. The shifts
    are fixed before any reply. The straightforward enumeration here
    prioritizes readability over transform speed.
    """
    t = len(sizes)
    dim = t*width
    vectors = [getbits(dim) for _ in range(basis_size)]
    shifts = [0]+[1 << j for j in range(dim)]
    sums = [0]
    for v in vectors:
        sums += [z ^ v for z in sums]
    counts = [Counter() for _ in sizes]
    samples = {}
    for u, z in enumerate(sums[1:], 1):
        for j, shift in enumerate(shifts):
            reply = ask(z ^ shift)
            if j == 0 and reply.mark is not None:
                table, row = reply.mark
                counts[table][row] += 1
            samples.setdefault(reply.tag, []).append((u, j))

    def words():
        for tag, observations in samples.items():
            for guess in range(len(sums)):
                total = [0]*(dim+1)
                for u, j in observations:
                    total[j] += 1-2*parity(guess & u)
                if not all(total):
                    continue
                freq = sum((x*total[0] < 0) << j for j, x in enumerate(total[1:]))
                rows = [(freq >> (i*width)) % (1 << width) for i in range(t)]
                yield tuple(rows)
                if tag[0] >= 0:
                    i = tag[0]
                    for x in range(sizes[i]):
                        rows[i] = x
                        yield tuple(rows)

    return words(), counts


class State:
    """Each table sees its own initial row number and selected additional bits.

    Row contents are stored at the original bit positions in a single word.
    At a node only their local list indices are used in parity queries.
    """

    def __init__(self, base, visible=None, rows=None):
        self.base = base
        self.t = len(base.sizes)
        self.w = base.width
        self.cap = 1 << self.w
        self.full = (1 << (self.w*self.t))-1
        self.visible = (tuple((self.cap-1) << (i*self.w) for i in range(self.t))
                        if visible is None else visible)
        self.rows = (tuple(tuple(a << (i*self.w) for a in range(q))
                           for i, q in enumerate(base.sizes)) if rows is None else rows)

    def unpack(self, word):
        return tuple((word >> (self.w*i)) % self.cap for i in range(self.t))

    def original(self, chosen):
        return tuple((self.rows[i][x] >> (self.w*i)) % self.cap
                     for i, x in enumerate(chosen))

    def instance(self):
        links = []
        for i, j, a, b in self.base.links:
            left = [a[(x >> (self.w*i)) % self.cap] for x in self.rows[i]]
            right = [b[(x >> (self.w*j)) % self.cap] for x in self.rows[j]]
            links.append((i, j, left, right))
        for i in range(self.t):
            for j in range(i+1, self.t):
                common = self.visible[i] & self.visible[j]
                if common:
                    links.append((i, j, [x & common for x in self.rows[i]],
                                  [x & common for x in self.rows[j]]))
        return Tables(self.w, tuple(map(len, self.rows)), tuple(links))

    def child(self, table, keep, b):
        if not (1 <= b <= self.w and 1 <= len(keep) <= self.cap >> b):
            raise ValueError('Bad restriction budget')
        visible = list(self.visible)
        rows = list(self.rows)
        additions = [0]
        for _ in range(b):
            missing = self.full ^ visible[table]
            if not missing:
                break
            bit = missing & -missing
            visible[table] |= bit
            additions += [x | bit for x in additions]
        rows[table] = tuple(self.rows[table][a] | y for a in keep for y in additions)
        return State(self.base, tuple(visible), tuple(rows))

    def solve(self, b, observe):
        for i, v in enumerate(self.visible):
            if v == self.full:
                # A full row is already a candidate for the original instance.
                return next((self.unpack(x) for x in self.rows[i]
                             if self.base.accepts(self.unpack(x))), None)
        current = self.instance()
        words, counts = observe(current)
        for word in words:
            if current.accepts(word):
                out = self.original(word)
                assert self.base.accepts(out)
                return out
        for i, hist in enumerate(counts):
            keep = [x for x, _ in hist.most_common(self.cap >> b)]
            if keep:
                ans = self.child(i, keep, b).solve(b, observe)
                if ans is not None:
                    return ans
        return None


def isolate(instance, masks, target):
    """Intersect the initial tuples with a binary affine filter.

    One chunk of at most width hash bits at a time. Every step table
    lists (incoming sum, row number) with deterministic outgoing sum.
    Endpoint requirements use redundant equality links to the base rows.
    """
    w = instance.width
    sizes, links = list(instance.sizes), list(instance.links)
    for start in range(0, len(masks), w):
        chunk = masks[start:start+w]
        radix = 1 << len(chunk)
        previous = None
        for i, q in enumerate(instance.sizes):
            index = len(sizes)
            pairs = list(product(range(radix), range(q)))
            sizes.append(len(pairs))
            incoming = [a for a, _ in pairs]
            out = [a ^ pack([parity((mask >> (i*w)) & x) for mask in chunk], 1)
                   for a, x in pairs]
            links.append((i, index, range(q), [x for _, x in pairs]))
            if previous is None:
                links.append((i, index, [0]*q, incoming))
            else:
                links.append((index-1, index, previous, incoming))
            previous = out
        links.append((i, index, [(target >> start) % radix]*q, previous))
    return Tables(2*w, tuple(sizes), tuple(links))


def from_cnf(n, clauses, groups):
    """Tabulate all triples of variable groups. Literals use 1-based indices."""
    if not 3 <= groups <= n:
        raise ValueError('Expected 3 <= groups <= number of variables')
    blocks = [tuple(range(i, n, groups)) for i in range(groups)]
    triples = list(combinations(range(groups), 3))
    local = [[] for _ in triples]
    for clause in clauses:
        if len(clause) > 3 or any(not 1 <= abs(v) <= n for v in clause):
            raise ValueError('Expected clauses of width at most three')
        scope = {(abs(v)-1) % groups for v in clause}
        i = next(i for i, t in enumerate(triples) if scope.issubset(t))
        local[i].append(clause)
    tables, scopes, links = [], [], []
    for i, triple in enumerate(triples):
        indices = sorted(v for j in triple for v in blocks[j])
        scope = sum(1 << v for v in indices)
        rows = []
        for bits in product(range(2), repeat=len(indices)):
            z = sum(x << j for x, j in zip(bits, indices))
            if all(any(((z >> (abs(v)-1)) & 1) == (v > 0) for v in clause)
                   for clause in local[i]):
                rows.append(z)
        for j, earlier in enumerate(tables):
            overlap = scope & scopes[j]
            if overlap:
                links.append((j, i, [x & overlap for x in earlier], [x & overlap for x in rows]))
        tables.append(rows)
        scopes.append(scope)
    return Tables(3*((n+groups-1)//groups), tuple(map(len, tables)), tuple(links)), tables
