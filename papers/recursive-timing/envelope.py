"""Exact finite check of the nonuniform envelope construction. Python 3.10+."""

from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from math import comb

# Three upward jumps. Beyond N the finite test sets r_n = 0 and h = 1.
RAW = (F(1, 8), F(1, 4), F(1, 512), F(1, 64), F(1, 2048), F(1, 512))
N = len(RAW)
# A completed k-leaf subtree can wait through at most 2(n-k) later returns.
TAIL = tuple(max((1 + 2 * (j-i)) * RAW[j] for j in range(i, N))
             for i in range(N))
A = F(2, 3)
EXPANSION = 2 * A


@cache
def trees(n):
    """Preorder words of all ordered full binary trees with n leaves."""
    if n == 1:
        return ("0",)
    return tuple("1" + left + right
                 for i in range(1, n)
                 for left in trees(i) for right in trees(n - i))


def first_tree_length(bits):
    slots = 1
    for length, bit in enumerate(bits, 1):
        slots += 1 if bit == "1" else -1
        if not slots:
            return length
    return 0


def height(bits):
    length = first_tree_length(bits)
    if not length:
        return F(1)
    return 1 + (1 << length) * TAIL[(length - 1) // 2]


def refine(values):
    """Take one discounted step on every cell of the doubled dyadic grid."""
    d = len(values)
    # At cell k, the four indices refer to y, shift(y), 0y and 1y.
    return [max(values[k // 2], A * max(values[k % d], values[k // 4],
                                         values[d // 2 + k // 4]))
            for k in range(2 * d)]


def envelope():
    depth = 2 * N - 1
    values = [height(format(i, f"0{depth}b")) for i in range(1 << depth)]
    maximum = max(values)
    steps = 0
    # Longer walks cannot improve on the unit floor.
    while A ** (steps + 1) * maximum > 1:
        values = refine(values)
        steps += 1
    d = len(values)
    for k, next_value in enumerate(refine(values)):
        value, shifted = values[k // 2], values[k % d]
        assert next_value == value
        assert A * value <= shifted <= value / A
    print(f"Envelope depth {steps}, cells {d}, fixed-point and ratio checks {2*d}")
    return values


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    values = envelope()
    d = len(values)
    total = sum(values)
    mean = total / d
    knots = tuple(s / total for s in accumulate(values, initial=F(0)))
    threshold = knots[d // 2]

    def lift(x):
        """Interpolate the normalized primitive g exactly, including x = 1."""
        assert 0 <= x <= 1
        i = min(int(x * d), d - 1)
        return knots[i] + (x * d - i) * (knots[i + 1] - knots[i])

    def unlift(z):
        assert 0 <= z <= 1
        i = min(bisect_right(knots, z) - 1, d - 1)
        return (i + (z - knots[i]) / (knots[i + 1] - knots[i])) / d

    @cache
    def interval(word):
        k, q = int(word, 2), 1 << len(word)
        return lift(F(k, q)), lift(F(k + 1, q))

    def center(word):
        lo, hi = interval(word)
        return (lo + hi) / 2

    def core(word):
        # Middle half after lifting, not the lift of the middle half.
        lo, hi = interval(word)
        return (3 * lo + hi) / 4, (lo + 3 * hi) / 4

    def write(word, error):
        """Propagate the entire possible output interval at every node."""
        if word != "0":
            cut = 1 + first_tree_length(word[1:])
            # The left child may drift for every event of the right child.
            # The right child is used immediately on completion.
            for child, waits in ((word[1:cut], len(word) - cut),
                                 (word[cut:], 0)):
                lo, hi = write(child, error)
                a, b = core(child)
                assert a <= lo - waits * error <= hi + waits * error <= b
        # Both child intervals lie on the appropriate constant plateau.
        return center(word) - error, center(word) + error

    def read(word, bounds, error):
        lo, hi = bounds
        for bit in word:
            assert hi < threshold if bit == "0" else lo > threshold
            # The branch is increasing, so endpoints suffice for all errors.
            lo = max(F(0), lift(2 * unlift(lo) - int(bit)) - error)
            hi = min(F(1), lift(2 * unlift(hi) - int(bit)) + error)
            assert lo <= hi

    words = sorted(w for n in range(1, N + 1) for w in trees(n))
    count = drift = 0
    for n in range(1, N + 1):
        assert len(trees(n)) == comb(2 * n - 2, n - 1) // n
        error = (1 - 1 / EXPANSION) * RAW[n - 1] / (4 * mean)
        for word in trees(n):
            lo, hi = interval(word)
            assert (hi - lo) * mean >= TAIL[n - 1]
            bounds = write(word, error)
            assert core(word)[0] <= bounds[0] <= bounds[1] <= core(word)[1]
            read(word, bounds, error)
            count += len(word)
            for i, bit in enumerate(word):
                if bit == "1":
                    j = i + 1 + first_tree_length(word[i+1:])
                    drift += first_tree_length(word[j:])
    print(f"Pending-scalar drift steps {drift}")
    print(f"Mean density {mean}, threshold {threshold}")
    print(f"Trees and width checks {len(words)}, noisy nodes {count}, read bits {count}")

    # The full Cartesian grid includes parents with up to 2N leaves.
    # Bounds across adjacent plateaus telescope to all pairs on each axis.
    checks = 0
    for x, y in zip(words, words[1:]):
        gap = core(y)[0] - core(x)[1]
        assert gap > 0
        for w in words:
            dx = abs(center("1" + y + w) - center("1" + x + w))
            dy = abs(center("1" + w + y) - center("1" + w + x))
            assert dx * EXPANSION <= 4 * gap
            assert dy * EXPANSION ** 2 <= 4 * gap
            checks += 2
    print(f"Adjacent plateau Lipschitz checks {checks}")


if __name__ == "__main__":
    main()
