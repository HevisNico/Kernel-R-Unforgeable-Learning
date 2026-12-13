"""Feed the existing crossed first-difference circuit into a local reader.

Pulse flags in the live test come from the OS. The public T4 data are a
separate short replay. Neither path establishes a physical entropy rate.
"""
from functools import lru_cache
from itertools import product
import sys

from model import ROOT

sys.path.insert(0, str(ROOT / 'first-difference'))
from network import Circuit


def release(net, pairs):
    public, first, second, _, after = net.run(pairs)
    value = {(1, 0): 0, (0, 1): 1, (0, 0): None}[first[-1]]
    return value, (public, first[:-1], second, after)


@lru_cache(maxsize=1)
def crossed_table():
    """Compile the 58-cell network on its 64 ordered one-split inputs."""
    net = Circuit(crossed=True)
    lanes = (('F', 's'), ('s', 'F'))
    table = {}
    seen = set()
    for word in product((0, 1), repeat=6):
        result, view = release(net, [lanes[x] for x in word])
        table[bytes(word)] = result
        if result is not None:
            seen.add(view)
    if len(seen) != 1:
        raise ArithmeticError("different public records on accepted inputs")
    return table


def pulse(b):
    # Independent lanes. P(left fires) = 1/2, P(right fires) = 1/4.
    # A one-pulse split always has the same public count. Code 2 is a tie.
    a, other = b & 1, int((b >> 1) & 3 == 0)
    return other if a != other else 2


FLAGS = bytes(map(pulse, range(256)))


def crossed_bits(draw, required):
    """Fixed groups in arrival order. Discard ties before grouping by count.

    The circuit alone decides acceptance and parity. Never re-pair after
    inspecting the private orientation or the pass status of a bank.
    """
    lookup = crossed_table()
    pending, out = b"", bytearray()
    for _ in range(256):
        active = draw(65536).translate(FLAGS).replace(b"\x02", b"")
        active = pending + active
        cut = len(active) - len(active) % 6
        pending = active[cut:]
        for k in range(0, cut, 6):
            bit = lookup[active[k:k+6]]
            if bit is not None:
                out.append(bit)
                if len(out) == required:
                    return bytes(out)
    raise RuntimeError("crossed source exhausted, no output")
