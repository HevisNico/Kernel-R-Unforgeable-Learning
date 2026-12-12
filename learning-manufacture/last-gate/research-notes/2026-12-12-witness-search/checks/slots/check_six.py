"""Binary rank checks for the block-to-bit degree argument. Standard library and the local compiler tests."""
from itertools import combinations, product
from math import comb
from random import Random

from check_public import check_coordinates
from check_slots import check_decoder


def add(basis, row):
    while row:
        pivot = row.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = row
            return
        row ^= basis[pivot]


def check(widths, slots, degree):
    # Independent variables are the truth values at every mask.
    # Mixed differences at zero in distinct slots must vanish above degree.
    pulses = []
    offset = 0
    for width in widths:
        pulses.extend(i << offset for i in range(1, 1 << width))
        offset += width
    basis = {}
    for size in range(degree + 1, slots + 1):
        for directions in combinations(pulses, size):
            # Repeated directions yield zero in characteristic two.
            points = [0]
            for p in directions:
                points += [m ^ p for m in points]
            row = 0
            for m in points:
                row ^= 1 << m
            add(basis, row)
    dim = 2**offset - len(basis)
    predicted = sum(comb(offset, k) for k in range(degree + 1))
    print(widths, slots, degree, len(basis), dim, predicted)
    return dim, predicted


def check_six_slot_table():
    # The small instance of (10) in check_slots.py, with six slots.
    # Legal pulses are 0, 1, 2, 3 on one block or 4 on the other.
    basis = {}
    for codes in product(range(5), repeat=6):
        active = [4*i + v-1 for i,v in enumerate(codes) if v]
        m = 0
        for v in codes:
            m ^= v
        row = (1 << m) | (1 << 200)
        for i in active:
            row |= (1 << (8*(i+1)+m)) | (1 << (201+i))
        for i,j in combinations(active, 2):
            # Leave gaps for within-slot pairs, which cannot occur.
            row |= 1 << (225 + i*24 + j)
        add(basis,row)
    print("Six-slot table rank on all 15,625 tuples:", len(basis))
    assert len(basis) == 350


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    assert check([3,2,1],4,1) == (7,7)
    assert check([3,1,1,1,1,1],6,2) == (37,37)
    assert check([1]*6,5,2) == (23,22)
    check_six_slot_table()
    check_decoder(6, Random(18))
    check_coordinates(count=6)
