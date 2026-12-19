"""Construct and decode the one-batch exclusion queries. Python 3.10+.

A label is an integer in [0,q). Each filter is a tuple of (mask, bit)
equations over the input bits. Query (i,j) uses filter i and map j.
Generation does not access the hidden set. Random instances use the
caller's randrange source, for example random.Random for repeatable tests.
"""

from dataclasses import dataclass
from itertools import combinations
from math import comb


def field_degree(width):
    d = 2
    while d < width:
        d *= 3
    return d


def multiply(x, y, d):
    """Polynomial product in the binary field of degree d = 2 * 3**u."""
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
    # X^d = 1 + X^(d/2). At most two folds for degrees below 2d.
    mask = (1 << d) - 1
    while out >> d:
        top = out >> d
        out = (out & mask) ^ top ^ (top << (d // 2))
    return out


@dataclass(frozen=True)
class PrefixMap:
    length: int
    q: int
    degree: int
    values: tuple

    def label(self, prefix):
        if not self.degree:
            return self.values[prefix]
        out = 0
        for c in reversed(self.values):
            out = multiply(out, prefix, self.degree) ^ c
        return out % self.q


def make_map(length, q, cap, degree, rand):
    if (1 << length) <= cap:
        # The whole domain fits the budget, so take independent labels.
        return PrefixMap(length, q, 0,
                         tuple(rand.randrange(q) for _ in range(1 << length)))
    coeffs = tuple(rand.randrange(1 << degree) for _ in range(cap))
    return PrefixMap(length, q, degree, coeffs)


def parameters(n, q, block=None):
    if n < 1 or q < 2:
        raise ValueError("use positive n and q >= 2")
    b = n.bit_length() if block is None else block
    if not 1 <= b <= n:
        raise ValueError("invalid block length")
    h = (n + b - 1) // b
    denom = q if q & (q - 1) == 0 else 2 * q
    a, left, right = 0, 1 << (b + 4), 1
    while left > right:
        left *= denom - 1
        right *= denom
        a += 1
    cap = h * a * (q - 1).bit_length() + (100 * h - 1).bit_length()
    return b, h, a, cap


def allows(equations, x):
    return all((mask & x).bit_count() % 2 == bit for mask, bit in equations)


def decode_layer(prefixes, step, maps, replies, cap):
    new = []
    for old in prefixes:
        for x in range(old << step, (old + 1) << step):
            if all(f.label(x) != d for f, d in zip(maps, replies)):
                new.append(x)
                if len(new) >= cap:
                    return []
    return new


@dataclass(frozen=True)
class Batch:
    n: int
    q: int
    cap: int
    layers: tuple
    filters: tuple

    @property
    def queries(self):
        return len(self.filters) * sum(map(len, self.layers))

    def classify(self, i, layer, column, x):
        """Return the query label of word x, or None when filtered out."""
        if allows(self.filters[i], x):
            f = self.layers[layer][column]
            return f.label(x >> (self.n - f.length))
        return None

    def decode(self, answers):
        """answers[i][layer][column] is one excluded label. No witness tests."""
        if len(answers) != len(self.filters):
            raise ValueError("wrong number of filters")
        result = set()
        for equations, matrix in zip(self.filters, answers):
            if len(matrix) != len(self.layers):
                raise ValueError("wrong number of layers")
            prefixes, depth = [0], 0
            for maps, row in zip(self.layers, matrix):
                if len(row) != len(maps) or any(not 0 <= d < self.q for d in row):
                    raise ValueError("supply one legal alphabet symbol per map")
                length = maps[0].length
                prefixes = decode_layer(prefixes, length - depth, maps, row, self.cap)
                depth = length
            result.update(x for x in prefixes if allows(equations, x))
        return sorted(result)


def make_batch(n, q, rand, *, singleton=False, block=None):
    """All questions are chosen here. singleton=True uses the whole domain once."""
    b, h, a, cap = parameters(n, q, block)
    degree = field_degree(max(n, (2 * q - 1).bit_length()))
    layers = tuple(tuple(make_map(min(n, b * i), q, cap, degree, rand)
                         for _ in range(a)) for i in range(1, h + 1))
    filters = ((),) if singleton else tuple(
        tuple((rand.randrange(1 << n), rand.randrange(2)) for _ in range(j))
        for j in range(1, n + 2) for _ in range(16))
    return Batch(n, q, cap, layers, filters)


def suffix_queries(size, q):
    """Generate the q-1 singleton anchors. The suffix is implicit, indexed from 0."""
    if not 2 <= q <= size:
        raise ValueError("need 2 <= q <= size")
    return combinations(range(size - 1), q - 1)


def decode_suffix(size, q, answers):
    anchors = tuple(range(q - 1))
    while anchors[-1] < size - 1:
        d = answers[anchors]
        if d == q - 1:
            break
        if not 0 <= d < q - 1:
            raise ValueError("invalid label")
        anchors = anchors[:d] + anchors[d+1:] + (anchors[-1] + 1,)
    return anchors


def feedback_cost(size, q):
    if not 2 <= q <= size:
        raise ValueError("need 2 <= q <= size")
    count = 0
    while size >= q:
        size -= size // q
        count += 1
    return count


def batch_bounds(size, q):
    return (comb(size, q - 1) + q - 1) // q, comb(size - 1, q - 1)

