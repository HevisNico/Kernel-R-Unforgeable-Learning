"""Public re-encoding of rejected trials. Variable-time research code.

All times run from the low bit up. No hidden or analogue input is used.
The public frame and rank together recover the complete original record.
"""
from math import comb
from typing import NamedTuple


class ShortSample(ValueError):
    pass


class Encoding(NamedTuple):
    frame: tuple
    value: int
    total: int
    centres: int

    def split(self, width=6543, margin=160):
        """Return the public string and the public quotient, before screening."""
        if width < 1 or margin < 0:
            raise ValueError("invalid width or margin")
        if self.total < 1 << (width + margin):
            raise ShortSample("insufficient public capacity")
        if self.value >= (self.total >> width) << width:
            raise ShortSample("incomplete last interval")
        return self.value & ((1 << width) - 1), self.value >> width


def groups(keep, two, size):
    """Odd internal sites whose two neighbours and centre are rejections."""
    full = (1 << size) - 1
    if not (0 <= keep <= full and 0 <= two <= full and not keep & two):
        raise ValueError("malformed record")
    reject = full ^ keep
    odd = ((1 << (2 * (size // 2))) - 1) // 3 * 2
    centres = odd & reject & (reject << 1) & (reject >> 1)
    left, right = two << 1, two >> 1
    return (centres & ~left & ~right, centres & ~left & right,
            centres & left & ~right, centres & left & right)


def places(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def rank(mask, two):
    weight = value = 0
    for i, bit in enumerate(places(mask)):
        if two & bit:
            weight += 1
            value += comb(i, weight)
    return weight, value, comb(mask.bit_count(), weight)


def unrank(mask, weight, value):
    if weight < 0 or not 0 <= value < comb(mask.bit_count(), weight):
        raise ValueError("invalid group rank")
    pos = list(places(mask))
    two = 0
    for i in reversed(range(len(pos))):
        if not weight:
            break
        cut = comb(i, weight)
        if value >= cut:
            value -= cut
            two |= pos[i]
            weight -= 1
    if weight or value:
        raise ArithmeticError("invalid remainder")
    return two


def encode(records, size=20480):
    if size <= 0:
        raise ValueError("invalid block count")
    frame = []
    value, total, centres = 0, 1, 0
    for edge in sorted(records):
        keep, two = records[edge]
        masks = groups(keep, two, size)
        selected = sum(masks)
        weights = []
        centres += selected.bit_count()
        for mask in masks:
            w, digit, radix = rank(mask, two)
            value += total * digit
            total *= radix
            weights.append(w)
        frame.append((edge, keep, two & ~selected, tuple(weights)))
    return Encoding(tuple(frame), value, total, centres)


def decode(frame, value, size=20480):
    records = {}
    for edge, keep, anchors, weights in frame:
        masks = groups(keep, anchors, size)
        if edge in records or anchors & sum(masks) or len(weights) != 4:
            raise ValueError("invalid frame")
        two = anchors
        for mask, w in zip(masks, weights):
            radix = comb(mask.bit_count(), w)
            if not radix:
                raise ValueError("invalid group count")
            value, digit = divmod(value, radix)
            two |= unrank(mask, w, digit)
        records[edge] = (keep, two)
    if value:
        raise ValueError("invalid combined rank")
    return records


def public_coins(records, link):
    """Adapter for PR 64. Field three reports floor(log2 orbit size)."""
    link.need(set(records) == set(link.LINKS), "missing public records")
    link.need(all(k.bit_count() >= link.N for k, _ in records.values()),
              "too few private contacts")
    try:
        coded = encode(records, link.BLOCKS)
        bits, _ = coded.split(link.PUBLIC)
    except ValueError as exc:
        raise link.Abort(str(exc)) from exc
    link.screen(bits, link.PUBLIC)
    return bits & link.TAG, bits >> link.FIELD_BITS, coded.total.bit_length() - 1
