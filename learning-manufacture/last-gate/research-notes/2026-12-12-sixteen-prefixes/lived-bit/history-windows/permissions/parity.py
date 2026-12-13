"""One of two incompatible certificates over the Boolean cube, using only GF(2)."""
from functools import reduce
from itertools import combinations
from operator import and_, xor


def subset_masks(n, k):
    for j in range(k+1):
        for indices in combinations(range(n), j):
            yield sum(1 << i for i in indices)


def monomial(dimension, support):
    """Bit x of the result is 1 iff the indicated variables are all set at x."""
    assert 0 <= support < (1 << dimension)
    return sum(1 << x for x in range(1 << dimension) if x & support == support)


def dot(u, v):
    return (u & v).bit_count() & 1


def combine(generators, bits):
    return reduce(xor, (v for i, v in enumerate(generators) if bits >> i & 1), 0)


class Family:
    def __init__(self, d, m):
        assert d >= 0 and m >= 1
        self.d, self.m = d, m
        self.half = m*(d+1)
        self.dim = 2*self.half
        self.n = 1 << self.dim
        self.all = (1 << self.n)-1
        low = (1 << self.half)-1
        self.top = monomial(self.dim, low)
        self.dual_top = monomial(self.dim, low << self.half)
        self.basis = [monomial(self.dim, s) for s in subset_masks(self.dim, self.half-1)]
        self.noise = [monomial(self.dim, s) for s in subset_masks(self.dim, d)]

    def product(self, side, words):
        """One independently chosen degree-at-most-d perturbation per block."""
        assert side in (0, 1) and len(words) == self.m
        factors = []
        for j, word in enumerate(words):
            shift = side*self.half+j*(self.d+1)
            block = ((1 << (self.d+1))-1) << shift
            factors.append(monomial(self.dim, block) ^ combine(self.noise, word))
        return reduce(and_, factors)

    def verify_dual(self, bans, blocker):
        return (blocker & ~bans == 0 and dot(blocker, self.top) == 1
                and all(dot(blocker, low) == 0 for low in self.basis))

    def solve(self, bans):
        """Return ('path', support) or ('blocker', support) by elimination.

        Retain the origin of each equation as a bit mask. A contradiction
        gives a blocker directly. The result uses one bit per cube point.
        """
        assert 0 <= bans <= self.all
        pivots = {}
        pending = bans
        while pending:
            pt = pending & -pending
            pending ^= pt
            row = sum(1 << i for i, low in enumerate(self.basis) if low & pt)
            rhs, proof = int(bool(self.top & pt)), pt
            while row:
                j = row.bit_length()-1
                if j not in pivots:
                    pivots[j] = row, rhs, proof
                    break
                a, b, q = pivots[j]
                row, rhs, proof = row ^ a, rhs ^ b, proof ^ q
            else:
                if rhs:
                    assert self.verify_dual(bans, proof)
                    return 'blocker', proof
        coeff = 0
        for j in sorted(pivots):
            a, b, _ = pivots[j]
            if dot(a, coeff) != b:
                coeff |= 1 << j
        path = self.top ^ combine(self.basis, coeff)
        assert not path & bans
        return 'path', path
