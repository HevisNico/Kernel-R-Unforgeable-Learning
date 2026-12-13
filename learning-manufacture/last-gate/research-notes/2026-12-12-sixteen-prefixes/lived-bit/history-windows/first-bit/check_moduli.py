"""Finite tests of the mixed-modulus example and its shallow global control."""
from collections import Counter
from itertools import product


def mod6(bits):
    return int(sum(bits) % 6 == 0)


def mixed(a, blocks):
    return (sum(a) + sum((2**j)*(sum(b) % 2) for j, b in enumerate(blocks))) % 3


def with_mod6(a, blocks):
    # Three repeats compute divisibility by 2. Two repeats test divisibility by 3.
    representatives = [1] * sum(a)
    for j, block in enumerate(blocks):
        parity = 1 - mod6(list(block) * 3)
        representatives.extend([parity] * (2**j % 3))
    return next(t for t in range(3) if mod6((representatives + [1]*(-t % 3)) * 2))


def main():
    m = 3
    words = []
    for a in product(range(3), repeat=m):
        for bits in product(range(2), repeat=2*m):
            blocks = (bits[:m], bits[m:])
            trit = mixed(a, blocks)
            assert with_mod6(a, blocks) == trit
            words.append(trit)
    assert Counter(words) == {0: 576, 1: 576, 2: 576}
    print(f"Mixed-modulus control: {len(words)} inputs, exact trit recovery with MOD 6.")
    # Check that each affine shift used for amplification is uniform in
    # precisely the target sum class. No sampling or advice bound is tested.
    tested = 0
    for q in (2, 3):
        length = 4
        by_sum = {a: {z for z in product(range(q), repeat=length) if sum(z) % q == a}
                  for a in range(q)}
        for a, b, t in product(range(q), range(q), range(1, q)):
            if a == b:
                continue
            scale = (b-a) * pow(t, -1, q) % q
            for x in product(range(2), repeat=length):
                shifted = {tuple((w + scale*bit) % q for w, bit in zip(z, x))
                           for z in by_sum[a]}
                assert shifted == by_sum[(a + scale * sum(x)) % q]
                if sum(x) % q == t:
                    assert shifted == by_sum[b]
                tested += 1
    print(f"Affine residue translations: {tested} cases verified exactly.")
    print("All checks passed.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
