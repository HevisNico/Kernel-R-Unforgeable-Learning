"""Evaluate the explicit Boolean family in forms.md, Section 3.

Input order: data, first seed word, second seed word. Within each
seed word the low polynomial coefficient comes first. Python 3.10+.
"""


def field_width(length, c=4):
    if not isinstance(c, int) or c < 4:
        raise ValueError("c must be an integer at least four")
    width = 2
    if width*c > length:
        return 0
    while 3*width*c <= length:
        width *= 3
    return width


def multiply(x, y, w):
    """Polynomial multiplication modulo X^w + X^(w/2) + 1."""
    modulus = (1 << w) | (1 << (w//2)) | 1
    answer = 0
    while y:
        if y & 1:
            answer ^= x
        x <<= 1
        if x >> w:
            x ^= modulus
        y >>= 1
    return answer


def power(x, exponent, w):
    value = 1
    while exponent:
        if exponent & 1:
            value = multiply(value, x, w)
        x = multiply(x, x, w)
        exponent >>= 1
    return value


def cubic(data, a, b, w):
    """Factor the ordered triple sum into three polynomial evaluations."""
    n = len(data)
    value = 1
    for stride in (1, n, n*n):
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
    return cubic(bits[:n], a, b, w)
