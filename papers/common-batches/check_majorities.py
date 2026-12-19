"""Small exact checks for the degree-restricted construction. Python 3.10+."""

from fractions import Fraction
from itertools import product
from math import comb


def majority(block):
    """Use only the five displayed gates per carry-save step."""
    columns = [list(block)]
    steps = 0
    for j, column in enumerate(columns):
        while len(column) >= 3:
            u, v, w = column.pop(), column.pop(), column.pop()
            local = u ^ v
            answer, carry = local ^ w, (u & v) | (local & w)
            assert u + v + w == answer + 2 * carry
            column.append(answer)
            if j + 1 == len(columns):
                columns.append([])
            columns[j + 1].append(carry)
            steps += 1
    assert steps < len(block)
    assert sum(len(c) << i for i, c in enumerate(columns)) == len(block)
    # Ripple addition, including the final carry.
    carry, value = 0, 0
    for j, column in enumerate(columns):
        u, v = (column + [0, 0])[:2]
        value |= (u ^ v ^ carry) << j
        carry = (u & v) | ((u ^ v) & carry)
    value |= carry << len(columns)
    assert value == sum(block)
    return int(2 * value > len(block))


def check_adders():
    count = 0
    for r in range(1, 14, 2):
        for block in product(range(2), repeat=r):
            assert majority(block) == (sum(block) > r // 2)
            count += 1
    print(f"Majority inputs {count}")


def rank_on_set(monomials, subset):
    """Gaussian elimination over F_2, using bit vectors indexed by inputs."""
    basis = {}
    for monomial in monomials:
        v = monomial & subset
        while v:
            lead = v.bit_length() - 1
            if lead not in basis:
                basis[lead] = v
                break
            v ^= basis[lead]
    return len(basis)


def check_product():
    """Every pair of affine predictions on two blocks of three bits."""
    cube = range(64)
    all_points = (1 << 64) - 1
    monomials = []
    for mask in cube:
        degrees = ((mask & 7).bit_count(), (mask >> 3).bit_count())
        if sum(max(0, j - 1) for j in degrees) <= 2:
            monomials.append(sum(1 << x for x in cube if (x & mask) == mask))
    volume = sum(comb(3, a) * comb(3, b)
                 for a, b in product(range(4), repeat=2)
                 if max(0, a - 1) + max(0, b - 1) <= 2)
    assert len(monomials) == volume
    targets = [sum(1 << x for x in cube if (x & mask).bit_count() >= 2)
               for mask in (7, 56)]
    affine = [sum(1 << x for x in cube if (x & a).bit_count() % 2 == b)
              for a, b in product(cube, range(2))]
    maximum = 0
    seen = set()
    for p, q in product(affine, repeat=2):
        subset = all_points ^ ((targets[0] ^ p) | (targets[1] ^ q))
        if subset not in seen:
            assert subset.bit_count() <= volume
            assert rank_on_set(monomials, subset) == subset.bit_count()
            maximum = max(maximum, subset.bit_count())
            seen.add(subset)
    print(f"Affine pairs {len(affine)**2}, exact maximum {maximum}/64, volume {volume}/64")
    print(f"Distinct agreement sets with full restriction rank {len(seen)}")


def check_decoding():
    """All length-three words, Boolean oracles and pairs of generating masks."""
    count = 0
    for y, oracle in product(range(8), range(256)):
        signs = [(-1)**(((oracle >> r) & 1) ^ ((r & y).bit_count() % 2))
                 for r in range(8)]
        bias = sum(signs)
        if not bias:
            continue
        for i in range(3):
            # With the correct guessed parities, multiplying by the target
            # sign and the bias sign makes a positive vote correct.
            shifted = [signs[r ^ (1 << i)] * (1 if bias > 0 else -1)
                       for r in range(8)]
            votes = [shifted[a] + shifted[b] + shifted[a ^ b]
                     for a, b in product(range(8), repeat=2)]
            assert sum(votes) * 8 == 64 * 3 * abs(bias)
            assert sum((8 * v - 3 * abs(bias))**2 for v in votes) == 64 * 3 * (64 - bias**2)
            bad = sum(v < 0 for v in votes)
            assert bad * 3 * bias**2 <= 64 * 64
            count += 1
    print(f"Nonzero-bias decoding cases {count}")


def check_adaptive():
    """Off-path test values are arbitrary field elements, even non-Boolean."""
    count = 0
    for root, true_test, off_path, labels in product(range(2), range(2), range(5), range(16)):
        children = [off_path, off_path]
        children[root] = true_test
        poly = 0
        for a, b in product(range(2), repeat=2):
            if (labels >> (2 * a + b)) & 1:
                poly += (root if a else 1 - root) * (children[a] if b else 1 - children[a])
        assert poly % 5 == (labels >> (2 * root + true_test)) & 1
        count += 1
    print(f"Adaptive path evaluations {count}")


def walsh(values):
    """Unnormalized transform, in the order of the binary mask numbers."""
    data = list(values)
    half = 1
    while half < len(data):
        for start in range(0, len(data), 2 * half):
            for i in range(start, start + half):
                a, b = data[i], data[i + half]
                data[i], data[i + half] = a + b, a - b
        half *= 2
    return data


def product_chain(z, initial, pairs):
    """Return all pins, ANDs and XORs after a fixed initial majority."""
    word = initial << (4 * pairs)
    acc = initial
    for j in range(pairs):
        u, v = (z >> (2 * j)) & 1, (z >> (2 * j + 1)) & 1
        acc ^= u & v
        word |= (u + 2 * v + 4 * (u & v) + 8 * acc) << (4 * j)
    return word


def check_mask_spectra():
    pairs = 3
    points = 1 << (2 * pairs)
    masks = 1 << (4 * pairs + 1)
    expectation = Fraction(3, 4)**pairs
    for initial in (0, 1):
        words = [product_chain(z, initial, pairs) for z in range(points)]
        counts = [0] * (1 << pairs)
        total = 0
        correlations = [0] * points
        for mask in range(masks):
            # Every selected accumulator contributes all the preceding ANDs.
            selection = 0
            for j in range(pairs):
                if mask & (4 << (4 * j)):
                    selection ^= 1 << j
                if mask & (8 << (4 * j)):
                    selection ^= (1 << (j + 1)) - 1
            counts[selection] += 1
            signs = [(-1)**((mask & word).bit_count() & 1) for word in words]
            peak = max(map(abs, walsh(signs)))
            assert peak << selection.bit_count() == points
            total += peak
            # A mask-dependent affine predictor cancels the pins and constant.
            for z, sign in enumerate(signs):
                affine = signs[0]
                for i in range(2 * pairs):
                    if z & (1 << i):
                        affine *= signs[1 << i] * signs[0]
                correlations[z] += affine * sign
        assert len(set(counts)) == 1
        assert Fraction(total, masks * points) == expectation
        second = Fraction(sum(c*c for c in correlations), points * masks**2)
        assert second == expectation  # equality in the bound for norm one
    assert 4**5 > 4 * 3**5
    assert Fraction(1, 20) - Fraction(2, 128) - Fraction(2, 256) > Fraction(1, 40)
    assert 21 * Fraction(1, 128) + 6 * Fraction(1, 8) < 1
    print(f"Product masks {2*masks}, mean peak and second moment {expectation}")


def check_affine_paths():
    """All depth-two parity trees on three bits, with arbitrary leaves."""
    count = 0
    for root, left, right, labels in product(range(8), range(8), range(8), range(16)):
        values = []
        for z in range(8):
            a = (root & z).bit_count() & 1
            b = ((right if a else left) & z).bit_count() & 1
            values.append((-1)**((labels >> (2 * a + b)) & 1))
        assert sum(map(abs, walsh(values))) <= 8 * 2**2
        count += 1
    print(f"Adaptive parity trees {count}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_adders()
    check_product()
    check_decoding()
    check_adaptive()
    check_mask_spectra()
    check_affine_paths()

