"""Labelled address family. Python 3.10+, standard library.

Input order: auxiliary trits, control trits, then row-major data.
The probe evaluator and the arithmetic circuit builder are independent.
A reduced Layout can be passed explicitly for finite checks.
"""
from dataclasses import dataclass
from functools import lru_cache


@dataclass(frozen=True)
class Layout:
    s: int
    j: int
    width: int
    groups: int
    repetitions: int

    @classmethod
    def family(cls, s, j, h):
        if h < 2 or not (s*s <= 1 << j <= 1 << ((h-1)*s)):
            raise ValueError("Check the range of q and h")
        groups = 1 << ((s**4 - 1).bit_length())
        return cls(s, j, (2*h+3)*s, groups, 10*s)

    def __post_init__(self):
        if min(self.s, self.j, self.width, self.groups, self.repetitions) < 1:
            raise ValueError("All parameters must be positive")
        if self.rows % self.groups:
            raise ValueError("The number of groups must divide the row count")

    @property
    def rows(self):
        return 1 << self.s

    @property
    def q(self):
        return 1 << self.j

    @property
    def shift_width(self):
        return max(self.s, self.j+1)

    @property
    def auxiliary(self):
        bits = self.width + 2*self.shift_width + self.groups*(self.j+1)*self.width
        return bits*self.repetitions

    @property
    def data(self):
        return self.auxiliary + self.rows

    @property
    def n(self):
        return self.data + self.rows*self.q


def remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def multiply(x, y, modulus):
    product = 0
    while y:
        if y & 1:
            product ^= x
        x <<= 1
        if x >= 1 << (modulus.bit_length()-1):
            x ^= modulus
        y >>= 1
    return product


@lru_cache(None)
def binary_field(width):
    # A reducible degree-w polynomial has a factor of degree <= w/2.
    # An irreducible of degree r divides X^(2^r) - X over F_2.
    for poly in range((1 << width) | 1, 1 << (width+1), 2):
        x = remainder(2, poly)
        power = x
        for _ in range(width//2):
            power = multiply(power, power, poly)
            if gcd(poly, power ^ x) != 1:
                break
        else:
            return poly
    raise ArithmeticError("No irreducible polynomial found")


def probe(layout, read, boolean=False):
    """Call read(index) once at each probe. Return F, or G if boolean."""
    indices = iter(range(layout.auxiliary))

    def parameter(count):
        result = 0
        for bit in range(count):
            parity = 0
            for _ in range(layout.repetitions):
                parity ^= read(next(indices)) & 1
            result |= parity << bit
        return result

    w = layout.width
    field = binary_field(w)
    shift_field = binary_field(layout.shift_width)
    base = parameter(w)
    offset = parameter(layout.shift_width)
    slope = parameter(layout.shift_width)
    fingerprint = 0
    for i in reversed(range(layout.rows)):
        fingerprint = multiply(fingerprint, base, field)
        fingerprint ^= read(layout.auxiliary+i) & 1

    value = 0
    size = layout.rows // layout.groups
    for group in range(layout.groups):
        projection = 0
        for bit in range(layout.j+1):
            mask = parameter(w)
            projection |= ((mask & fingerprint).bit_count() & 1) << bit
        for i in range(group*size, (group+1)*size):
            label = projection ^ offset ^ multiply(i, slope, shift_field)
            column = label & (layout.q-1)
            mode = (label >> layout.j) & 1
            trit = read(layout.data + i*layout.q + column)
            if boolean:
                value ^= int(trit == mode)
            else:
                value = (value + trit) % 3
    assert next(indices, None) is None
    return value


class Circuit:
    """Straight-line addition and multiplication modulo three."""

    def __init__(self, n):
        self.n = n
        self.gates = []
        self.zero = self.gate('+', self.gate('+', 0, 0), 0)

    def gate(self, op, a, b):
        self.gates.append((op, a, b))
        return self.n + len(self.gates) - 1

    def add(self, a, b):
        return self.gate('+', a, b)

    def mul(self, a, b):
        return self.gate('*', a, b)

    def bit(self, trit):
        x = self.add(self.mul(trit, trit), trit)
        return self.add(x, x)

    def xor(self, a, b):
        return self.add(self.add(a, b), self.mul(a, b))

    def parity(self, bits):
        acc = self.zero
        for bit in bits:
            acc = self.xor(acc, bit)
        return acc

    def product(self, a, b):
        # Polynomial convolution, followed by reduction from high degree.
        w = len(a)
        assert len(b) == w
        modulus = binary_field(w)
        coeff = [self.zero]*(2*w-1)
        for i in range(w):
            for j in range(w):
                coeff[i+j] = self.xor(coeff[i+j], self.mul(a[i], b[j]))
        for i in reversed(range(w, 2*w-1)):
            for j in range(w):
                if (modulus >> j) & 1:
                    coeff[i-w+j] = self.xor(coeff[i-w+j], coeff[i])
        return coeff[:w]

    def select(self, bits, data):
        data = list(data)
        assert len(data) == 1 << len(bits)
        for b in bits:
            next_layer = []
            for x, y in zip(data[::2], data[1::2]):
                diff = self.add(y, self.add(x, x))
                next_layer.append(self.add(x, self.mul(b, diff)))
            data = next_layer
        return data[0]


def trit_circuit(layout):
    """Produce gates accepted by reads/wiring.py for the ternary output."""
    c = Circuit(layout.n)
    indices = iter(range(layout.auxiliary))

    def parameter(width):
        return [c.parity(c.bit(next(indices)) for _ in range(layout.repetitions))
                for _ in range(width)]

    w, u = layout.width, layout.shift_width
    base = parameter(w)
    offset, slope = parameter(u), parameter(u)
    state = [c.zero]*w
    for i in reversed(range(layout.rows)):
        state = c.product(state, base)
        state[0] = c.xor(state[0], c.bit(layout.auxiliary+i))

    size = layout.rows // layout.groups
    selected = []
    for group in range(layout.groups):
        hashed = []
        for _ in range(layout.j+1):
            row = parameter(w)
            hashed.append(c.parity(c.mul(a, b) for a, b in zip(row, state)))
        for i in range(group*size, (group+1)*size):
            # Multiplication by the fixed index is a binary linear map.
            columns = [remainder(i << k, binary_field(u)) for k in range(u)]
            address = []
            for bit in range(layout.j):
                shift = c.parity(slope[k] for k in range(u) if (columns[k] >> bit) & 1)
                address.append(c.xor(c.xor(shift, offset[bit]), hashed[bit]))
            start = layout.data + i*layout.q
            selected.append(c.select(address, range(start, start+layout.q)))
    assert next(indices, None) is None
    out = c.zero
    for x in selected:
        out = c.add(out, x)
    return c.gates
