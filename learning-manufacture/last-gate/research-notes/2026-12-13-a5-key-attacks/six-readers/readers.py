"""One honest acquisition, one authenticated release per reader.

Finite research model, variable-time arithmetic. Never use to secure data.
The issuer sees all inputs. There is no public-key establishment here.
"""
from functools import reduce
from hmac import compare_digest
from operator import xor
from secrets import randbelow
from typing import NamedTuple

from host import ROLES, Frame, normalize, read, rebuild, split, strip

LANE = 336
S = 3 * LANE
N = 12 * S
WIRE = 10 * S
WIDTH = 18
BLOCKS = WIRE // WIDTH
MOD = (1 << 144) | 0x95


def multiply(x, y, modulus):
    """Polynomial-basis binary extension field. Both arguments are reduced."""
    top = 1 << (modulus.bit_length() - 1)
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & top:
            x ^= modulus
    return result


GF = tuple(bytes(multiply(x, y, 0x11B) for y in range(256)) for x in range(256))


def powers(t):
    x = 1
    for _ in range(68):
        yield x
        x = GF[x][t]


MATRIX = tuple(zip(*(powers(j) for j in range(1, 85))))


def pack(symbols):
    """Four independent uniform ranks give a uniform byte via rank modulo 4."""
    if len(symbols) != LANE:
        raise ValueError("expected one private block")
    return bytes(((a & 3) << 6) | ((b & 3) << 4) | ((c & 3) << 2) | (d & 3)
                 for a, b, c, d in zip(*[iter(symbols)] * 4, strict=True))


def moments(block):
    if len(block) != 84:
        raise ValueError("expected 84 bytes")
    return bytes(reduce(xor, (GF[a][b] for a, b in zip(row, block, strict=True)), 0)
                 for row in MATRIX)


class Fields(NamedTuple):
    point: int
    mask: int
    share: bytes


def fields(r, local):
    """Computed before trusting any part of the incoming public message."""
    if (type(r) is not int or r not in ROLES or type(local) is not bytes
            or len(local) != 2*S or max(local) >= 60):
        raise ValueError("invalid private input")
    start = (0, 0, 1, 2, 1, 2)[r] * LANE
    m = moments(pack(local[start:start+LANE]))
    return Fields(int.from_bytes(m[:18], "big"), int.from_bytes(m[18:36], "big"), m[36:])


def tag(wire, private):
    """Only for this fixed-length frame and a fresh pair of field elements."""
    if type(wire) is not bytes or len(wire) != WIRE:
        raise ValueError("wrong frame length")
    y = 0
    for start in range(0, WIRE, WIDTH):
        word = int.from_bytes(wire[start:start+WIDTH], "big")
        y = multiply(y ^ word, private.point, MOD)
    return (y ^ private.mask).to_bytes(WIDTH, "big")


def combine(secrets):
    return bytes(reduce(xor, column) for column in zip(*(p.share for p in secrets),
                                                       strict=True))


def materials(z):
    if type(z) is not bytes or len(z) != N:
        raise ValueError("fixed-size experiment only")
    return tuple(fields(r, strip(z, r)) for r in ROLES)


class Issued(NamedTuple):
    wire: bytes
    tags: tuple[bytes, ...]
    key: bytes  # stays local


def issue(z):
    f, _ = split(z)
    wire = f.wire()
    private = materials(z)
    return Issued(wire, tuple(tag(wire, p) for p in private), combine(private))


class Reader:
    """One local strip, fixed role, one submission, no retry after rejection."""

    def __init__(self, r, local):
        self.private = fields(r, local)
        self.r = r
        self.local = local
        self.used = False

    def _begin(self):
        if self.used:
            raise RuntimeError("experiment already consumed")
        self.used = True

    def accept(self, wire, own_tag):
        self._begin()
        return self._verified(wire, own_tag)

    def accept_products(self, y, own_tag):
        """Use only the original products as payload. Fail closed on ambiguity."""
        self._begin()
        if type(y) is not bytes or len(y) != 16*S:
            return None
        try:
            wire = normalize(y).wire()
        except ValueError:
            return None
        return self._verified(wire, own_tag)

    def _verified(self, wire, own_tag):
        if (type(own_tag) is not bytes or len(own_tag) != WIDTH or
                type(wire) is not bytes or len(wire) != WIRE or max(wire) >= 60):
            return None
        if not compare_digest(own_tag, tag(wire, self.private)):
            return None
        f = Frame.parse(wire)
        roots = read(f, self.r, self.local)
        return combine(materials(rebuild(f, roots)))


def sample():
    """Simulated private order bits. Discard out-of-range sextets."""
    z = bytearray()
    draws = 0
    while len(z) < N:
        q = randbelow(64)
        draws += 1
        if q < 60:
            z.append(q)
    return bytes(z), 6 * draws


if __name__ == "__main__":
    z, bits = sample()
    result = issue(z)
    recovered = [Reader(r, strip(z, r)).accept(result.wire, result.tags[r])
                 for r in ROLES]
    if not all(k == result.key and len(k) == 32 for k in recovered):
        raise RuntimeError("agreement failure")
    print(f"Simulated private bits consumed, including rejections = {bits}")
    print(f"Private labels = {N}. Labels per reader = {2*S}. Raw products = {16*S}.")
    print(f"Public frame = {WIRE} bytes. Six tags = {6*WIDTH} bytes.")
    print("Six disjoint readers agreed on 256 bits. No key or labels printed.")
