"""Evaluate the Boolean family of forms.md. Python 3.10+.

Input order: data, first seed, second seed. Each seed is given with
its lowest polynomial coefficient first.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cubic.boolean import field_width, multiply, power


def quartic(data, a, b, w):
    n = len(data)
    value = 1
    for stride in (1, n, n*n, n**3):
        base = power(a, stride, w)
        acc = 0
        for bit in reversed(data):
            acc = multiply(acc, base, w) ^ bit
        value = multiply(value, acc, w)
    return (value & b).bit_count() & 1


def evaluate(bits, c=4):
    bits = tuple(bits)
    if any(bit not in (0, 1) for bit in bits):
        raise ValueError("Expected binary input")
    w = field_width(len(bits), c)
    if not w:
        return 0
    n = len(bits)-2*w
    a = sum(bit << i for i, bit in enumerate(bits[n:n+w]))
    b = sum(bit << i for i, bit in enumerate(bits[n+w:]))
    return quartic(bits[:n], a, b, w)
