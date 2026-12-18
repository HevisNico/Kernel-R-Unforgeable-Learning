"""Run with Python 3.10+ and assertions enabled."""

from fractions import Fraction
from itertools import combinations, product

from edits import check_edits
from rooms import check_rooms


def check_cut():
    # Three gates. The middle gate is erased and its output is supplied
    # as a private bit. Both other gates remain. Its obligation can be
    # tested by the number of set bits among x and the first gate.
    def gate(table, x, y):
        return (table >> (2 * x + y)) & 1

    trials = 0
    for first, last, histogram in product(range(16), range(16), range(8)):
        for x, y in product(range(2), repeat=2):
            a = gate(first, x, y)
            b = (histogram >> (a + x)) & 1
            expected = gate(last, b, a)
            copies = [gate(last, z, a) for z in range(2)
                      if z == ((histogram >> (a + x)) & 1)]
            assert copies == [expected]
            trials += 1
    print(f"Interleaved cut: {trials} gate tables and input pairs")


def check_histogram():
    # K4 over the binary group. Each input and at most one binary
    # gate can contribute one bit after a unary map. The final table
    # on the histogram is arbitrary. Union precisely the weight classes
    # meeting the image to minimize false positives.
    edges = list(combinations(range(4), 2))
    inputs = list(product(range(2), repeat=6))
    image = {tuple(z[i] ^ z[j] for i, j in edges) for z in product(range(2), repeat=4)}
    legal = sum(1 << i for i, x in enumerate(inputs) if x in image)
    far = sum(1 << i for i, x in enumerate(inputs)
              if all(sum(a != b for a, b in zip(x, y)) >= 2 for y in image))
    assert legal.bit_count() == far.bit_count() == 8
    helpers = [sum(1 << t for t, x in enumerate(inputs) if table >> (2 * x[i] + x[j]) & 1)
               for i, j in combinations(range(6), 2) for table in range(16)]
    best = [64, 64, 64]
    for weights in product((-1, 0, 1), repeat=6):
        # Complementing a bit contributes -x up to a constant shift.
        buckets = [0] * 13
        for i, x in enumerate(inputs):
            buckets[6 + sum(w * bit for w, bit in zip(weights, x))] |= 1 << i
        raw = sum(b for b in buckets if b & legal)
        best[0] = min(best[0], (raw & ~legal).bit_count())
        best[2] = min(best[2], (raw & far).bit_count())
        for helper in helpers:
            carry = accepted = 0
            for b in buckets:
                merged = (b & ~helper) | carry
                if merged & legal:
                    accepted |= merged
                carry = b & helper
            if carry & legal:
                accepted |= carry
            best[1] = min(best[1], (accepted & ~legal).bit_count())
    assert best == [24, 12, 0]
    print(f"K4 histogram: {3**6 * len(helpers)} layouts, minimum exact false positives"
          f" {best[0]} then {best[1]} with a gate, minimum gap violations {best[2]} without it")


def check_coefficients():
    theta = 1 - Fraction(1, 10) / Fraction(59, 60)
    target = 4 * theta
    assert target == Fraction(212, 59)
    for a in range(4, 201):
        core = 3 * theta * (1 - Fraction(1, a))
        assert (core + 1 > target) == (a >= 27)
        assert core + theta < target
        if a in (26, 27, 30, 100):
            print(f"a={a}: full aggregation {float(core + 1):.6f},"
                  f" retained aggregation {float(core + theta):.6f},"
                  f" target {float(target):.6f}")
    print(f"Limiting description bound at the last v gates in units of v log2(v): {1-theta}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_coefficients()
    check_cut()
    check_histogram()
    check_edits()
    check_rooms()
