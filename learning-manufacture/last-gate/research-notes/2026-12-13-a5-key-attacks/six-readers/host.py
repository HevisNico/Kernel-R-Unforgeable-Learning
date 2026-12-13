"""Finite A5 product experiment. All labels are lexicographic ranks, not PR 65 IDs."""
from itertools import permutations
from typing import NamedTuple

PERMS = tuple(p for p in permutations(range(5))
              if sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0)
INDEX = {p: i for i, p in enumerate(PERMS)}
MUL = tuple(bytes(INDEX[tuple(p[x] for x in q)] for q in PERMS) for p in PERMS)
INV = bytes(row.index(0) for row in MUL)
ROLES = range(6)


def prod(a, b, c):
    return MUL[MUL[a][b]][c]


def size(word, factor):
    if (type(word) is not bytes or len(word) % factor or len(word) < 4 * factor
            or max(word) >= 60):
        raise ValueError("invalid A5 word")
    return len(word) // factor


def edges(s):
    if type(s) is not int or s < 4:
        raise ValueError("four distinct shifts required")
    for i in range(s):
        for t in range(4):
            yield i, t, (i + t) % s


def rows(s):
    for i, t, j in edges(s):
        for a in range(4):
            yield 4*i+a, 4*s+4*i+t, 8*s+4*j+a


def publish(z):
    return bytes(prod(z[u], z[v], z[w]) for u, v, w in rows(size(z, 12)))


class Frame(NamedTuple):
    d: tuple[bytes, ...]
    p: bytes
    e: tuple[bytes, ...]

    @property
    def s(self):
        return len(self.d[0])

    def wire(self):
        return b"".join(self.d[1:]) + self.p + b"".join(self.e[1:])

    @classmethod
    def parse(cls, wire):
        s = size(wire, 10)
        lanes = [wire[a*s:(a+1)*s] for a in range(10)]
        return cls((bytes(s), *lanes[:3]), wire[3*s:7*s], (bytes(s), *lanes[7:]))

    def products(self):
        return bytes(prod(self.d[a][i], self.p[4*i+t], self.e[a][j])
                     for i, t, j in edges(self.s) for a in range(4))


def split(z):
    """Issuer only. Return public coordinates and private roots separately."""
    s = size(z, 12)
    x, w = z[:4*s:4], z[8*s::4]
    d = tuple(bytes(MUL[z[4*i+a]][INV[x[i]]] for i in range(s)) for a in range(4))
    e = tuple(bytes(MUL[INV[w[j]]][z[8*s+4*j+a]] for j in range(s)) for a in range(4))
    p = bytes(prod(x[i], z[4*s+4*i+t], w[j]) for i, t, j in edges(s))
    return Frame(d, p, e), (x, w)


def rebuild(f, roots):
    x, w = roots
    s = f.s
    if len(x) != s or len(w) != s:
        raise ValueError("wrong number of roots")
    left = bytes(MUL[f.d[a][i]][x[i]] for i in range(s) for a in range(4))
    middle = bytes(prod(INV[x[i]], f.p[4*i+t], INV[w[j]]) for i, t, j in edges(s))
    right = bytes(MUL[w[j]][f.e[a][j]] for j in range(s) for a in range(4))
    return left + middle + right


def layer_options(y, a):
    """Independent public decoder for the longer, products-only representation."""
    s = size(y, 16)
    if a not in (1, 2, 3):
        raise ValueError("expected a nonzero layer")
    p, q = y[::4], y[a::4]
    for root in range(60):
        d = bytearray(s)
        e = bytearray(s)
        d[0] = root
        e[0] = prod(INV[p[0]], INV[root], q[0])
        for i in range(1, s):
            k = 4*(i-1)+1
            e[i] = prod(INV[p[k]], INV[d[i-1]], q[k])
            d[i] = prod(q[4*i], INV[e[i]], INV[p[4*i]])
        if all(prod(d[i], p[4*i+t], e[j]) == q[4*i+t] for i, t, j in edges(s)):
            yield bytes(d), bytes(e)


def normalize(y):
    s = size(y, 16)
    d, e = [bytes(s)], [bytes(s)]
    for a in (1, 2, 3):
        choices = list(layer_options(y, a))
        if len(choices) != 1:
            raise ValueError("inconsistent or ambiguous public record")
        da, ea = choices[0]
        d.append(da)
        e.append(ea)
    return Frame(tuple(d), y[::4], tuple(e))


def positions(s, r):
    """Six sets of 2s indices, stored in the order each reader expects."""
    if type(r) is not int or r not in ROLES or type(s) is not int or s < 4:
        raise ValueError("invalid reader or size")
    # Index of the first label of each of the two private lanes.
    ac, bc = 8*s, 4*s
    start, other = ((0, ac), (ac+1, 1), (2, bc), (3, bc+1),
                    (ac+2, bc+2), (ac+3, bc+3))[r]
    return tuple(lane + 4*i for lane in (start, other) for i in range(s))


def strip(z, r):
    return bytes(z[k] for k in positions(size(z, 12), r))


def read(f, r, local):
    """Receiver. The only private argument is its own 2s-symbol strip."""
    s = f.s
    if type(r) is not int or r not in ROLES or size(local, 2) != s:
        raise ValueError("invalid reader or strip")
    u, v = local[:s], local[s:]
    if r in (0, 1):
        left, right = (u, v) if r == 0 else (v, u)
        return (bytes(MUL[INV[f.d[r][i]]][left[i]] for i in range(s)),
                bytes(MUL[right[j]][INV[f.e[r][j]]] for j in range(s)))
    t = r - 2
    if r in (2, 3):
        x = bytes(MUL[INV[f.d[r][i]]][u[i]] for i in range(s))
        w = bytearray(s)
        for i in range(s):
            w[(i+t) % s] = prod(INV[v[i]], INV[x[i]], f.p[4*i+t])
        return x, bytes(w)
    w = bytes(MUL[u[j]][INV[f.e[t][j]]] for j in range(s))
    x = bytes(prod(f.p[4*i+t], INV[w[(i+t) % s]], INV[v[i]]) for i in range(s))
    return x, w
