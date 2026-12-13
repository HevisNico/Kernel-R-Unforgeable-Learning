"""Finite six-party experiment. Fresh independent inputs for one run only.

Variable-time reference code. No secure storage, hardware isolation or
protection against a malicious participant. Do not use for real secrets.
"""
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path
import sys
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import interval
import moments

NODES = range(6)
LINKS = tuple(combinations(NODES, 2))
N = 30                   # Decisions per independent M2 ring
BITS = 4096              # Accepted bits per link for the full lab test
BYTES = BITS // 8
ZERO = bytes(32)
TAG_SIZE = 18
T = (1 << 144) | 0x95


def edge(i, j):
    if i == j or i not in NODES or j not in NODES:
        raise ValueError("two different endpoints required")
    return min(i, j), max(i, j)


def observe(choices, n=N):
    """Use the existing M2 schedule and sampler, with bit i in slot i."""
    if n < 2 or not 0 <= choices < (1 << n):
        raise ValueError("invalid input to ring")
    bits = tuple((choices >> i) & 1 for i in range(n))
    out, _ = interval.observe(interval.ordered(bits), n)
    return sum(value << i for i, value in enumerate(out))


def counter_word(sample, n=N):
    """Base four with a leading 1. Two such words add without any carry."""
    if not 0 <= sample < 1 << n or not 2 <= n <= N:
        raise ValueError("invalid contact vector")
    return (1 << (2*n)) | sum(((sample >> i) & 1) << (2*i) for i in range(n))


def collect(sample, total, high, n=N):
    """Each endpoint uses its own contacts and only the summed contacts."""
    if total >> (2*n) != 2:
        raise ValueError("wrong number of writers")
    out = []
    for i in range(n):
        a = (sample >> i) & 1
        digit = (total >> (2*i)) & 3
        if digit-a not in (0, 1):
            raise ValueError("inconsistent observation")
        if digit == 1:
            out.append(a ^ int(high))
    return out


def pack(bits):
    if len(bits) < BITS:
        raise ValueError("too few split observations")
    return interval.pack(bits[:BITS])


def mul(x, y, modulus):
    result = 0
    top = 1 << (modulus.bit_length()-1)
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x & top:
            x ^= modulus
        y >>= 1
    return result


GF = moments.M
INV2, INV3 = moments.INV[2], moments.INV[3]
# The parent experiment uses shorter blocks. Reuse its points and arithmetic.
MATRICES = {n: moments.matrix(range(1, n+1), n-16) for n in (160, 176)}


def project(raw):
    return bytes(moments.dot(coeff, raw) for coeff in MATRICES[len(raw)])


def add(*words):
    if not words or any(len(w) != len(words[0]) for w in words):
        raise ValueError("inconsistent lengths")
    return reduce(xor, (int.from_bytes(w, "big") for w in words)).to_bytes(len(words[0]), "big")


class Link(NamedTuple):
    row: bytes
    auth: bytes
    lab: bytes


def derive(raw):
    if type(raw) is not bytes or len(raw) != BYTES:
        raise ValueError("expected 512 bytes")
    return Link(project(raw[:176]), project(raw[176:336]), project(raw[336:]))


def row(i, q, links):
    """A local vector plus the five masks that this endpoint holds."""
    if i not in NODES or len(q) != 32 or set(links) != set(NODES)-{i}:
        raise ValueError("invalid strip")
    own = b"".join(q.translate(GF[3 if j == i else 2]) for j in range(1, 6))
    return add(own, *(links[j].row for j in sorted(links)))


def recover(i, q, board):
    """Decode from one local contribution and the complete agreed board."""
    if type(board) is not bytes or len(board) != 960 or i not in NODES or len(q) != 32:
        raise ValueError("invalid board or private input")
    msg = add(*(board[k:k+160] for k in range(0, 960, 160)))
    if i:
        return add(q, msg[32*(i-1):32*i]).translate(GF[INV2])
    return add(q, *(msg[k:k+32] for k in range(0, 160, 32))).translate(GF[INV3])


def tag(link, sender, receiver, phase, message):
    """One independent point and mask per direction and phase."""
    edge(sender, receiver)
    if phase not in (1, 2) or len(message) != (160 if phase == 1 else 960):
        raise ValueError("invalid phase or length")
    k = (2*(phase-1) + int(sender > receiver))*36
    u = int.from_bytes(link.auth[k:k+18], "big")
    v = int.from_bytes(link.auth[k+18:k+36], "big")
    padded = message + bytes((-len(message)) % TAG_SIZE)
    acc = 0
    for i in range(0, len(padded), TAG_SIZE):
        acc = mul(acc ^ int.from_bytes(padded[i:i+TAG_SIZE], "big"), u, T)
    return (acc ^ v).to_bytes(TAG_SIZE, "big")


def lab_row(i, key, links):
    """Honest-run equality check only. Never reuse the message masks.

    XOR across all six rows gives the five differences K0 XOR Ki.
    """
    own = b"".join(key if i in (0, j) else ZERO for j in range(1, 6))
    return add(own, *(links[j].lab for j in sorted(links)))
