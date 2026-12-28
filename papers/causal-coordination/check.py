"""Finite exact checks for the causal sampling bounds (Python 3.10+).

Run with python3 check.py. All probabilities use rational arithmetic.
These examples do not establish any asymptotic or high-probability claim.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


# Three independent binary seeds, with overlapping, nonconsecutive users.
SCOPES = ((0,), (1,), (2,), (0, 1), (1, 2))
N = len(SCOPES)
WORDS = range(1 << N)
SEED_BIASES = (F(1, 2), F(1, 3), F(2, 3))
SEEDS = {
    u: prod(p if bit else 1 - p for p, bit in zip(SEED_BIASES, u))
    for u in product((0, 1), repeat=len(SEED_BIASES))
}
P = F(1, 4)
NOISE = {e: P**e.bit_count() * (1 - P)**(N - e.bit_count()) for e in WORDS}


def run(u, e, cut=0, coins=0):
    """Return pre-flip X and public Y. The earliest bit is the low bit."""
    y = []
    x = 0
    for i, scope in enumerate(SCOPES):
        bit = sum(u[j] for j in scope) % 2
        if i in (1, 2):
            bit ^= y[i - 1]
        elif i == 3:
            bit ^= y[2 if y[0] else 1]
        elif i == 4:
            bit ^= y[1 if y[3] else 0]
        if cut >> i & 1:
            bit = coins >> i & 1
        x |= bit << i
        y.append(bit ^ (e >> i & 1))
    return x, sum(b << i for i, b in enumerate(y))


def cut_law(e, cut):
    """Fresh fair coins at cut sites; later events read the new public bits."""
    law = Counter()
    for u, weight in SEEDS.items():
        for coins in WORDS:
            if coins & ~cut == 0:
                law[run(u, e, cut, coins)] += weight / (1 << cut.bit_count())
    assert sum(law.values()) == 1
    return law


def check_reservoir():
    # Two iid slots per seed. By exchangeability the first run can always
    # select slot 0. Condition on its values u, not on the unused slots v.
    # A second selector s uses u[j] if s[j] == 0 and v[j] otherwise.
    cuts = {
        s: sum(1 << i for i, scope in enumerate(SCOPES) if any(s[j] == 0 for j in scope))
        for s in SEEDS
    }
    joint = Counter()
    comparisons = 0
    tight = 0
    for e, noise_mass in NOISE.items():
        # Freeze the flip word before testing the cut on X. At fixed e,
        # x <-> y is a bijection, so the joint atom test checks both laws.
        laws = {a: cut_law(e, a) for a in set(cuts.values())}
        mean = Counter()
        for u, first_mass in SEEDS.items():
            for s, a in cuts.items():
                second = Counter()
                for v, spare_mass in SEEDS.items():
                    seeds = tuple(v[j] if slot else u[j] for j, slot in enumerate(s))
                    second[run(seeds, e)] += spare_mass
                assert sum(second.values()) == 1
                for x in WORDS:
                    atom = (x, x ^ e)
                    bound = (1 << a.bit_count()) * laws[a][atom]
                    assert second[atom] <= bound
                    comparisons += 1
                    tight += int(a != 0 and bound == second[atom] > 0)
                for atom, mass in second.items():
                    mean[atom] += first_mass * mass / len(cuts)
        assert mean == laws[0]  # Averaging the restricted sampler recovers Q.
        for atom, mass in mean.items():
            joint[atom] += noise_mass * mass
    assert sum(joint.values()) == 1 and tight > 0
    print(f"Reservoir: {len(NOISE)} noise words, {comparisons} conditional atom bounds")
    print(f"Positive equalities with nonempty cut: {tight}")
    return joint


def check_flips(joint):
    """The expected distance identity survives adaptive reads of past flips."""
    for c in WORDS:
        before = sum(w * (x ^ c).bit_count() for (x, y), w in joint.items())
        after = sum(w * (y ^ c).bit_count() for (x, y), w in joint.items())
        assert after == N * P + (1 - 2 * P) * before
    print(f"Adaptive distance identities: {len(WORDS)} centers, flip probability {P}")


def subspaces(k):
    spaces = {frozenset({0})}
    for _ in range(k):
        spaces = {space.union(x ^ v for x in space)
                  for space in spaces for v in WORDS if v not in space}
    return spaces


def rank_mass(weights, r, span=frozenset({0})):
    """Sum products over ordered linearly independent r-tuples."""
    if r == 0:
        return F(1)
    return sum(w * rank_mass(weights, r - 1, span.union(x ^ c for x in span))
               for c, w in weights.items() if c not in span and w)


def check_rank(joint, r):
    k = 3
    spaces = subspaces(k)
    assert len(spaces) == 155
    law = Counter()
    for (_, y), mass in joint.items():
        law[y] += mass
    offsets = {0, 1}
    weights = {c: sum(law[c ^ t] for t in offsets) for c in WORDS}
    assert sum(weights.values()) == len(offsets)
    total = F(0)
    for code in spaces:
        unrestricted = rank_mass({c: weights[c] for c in code}, r)
        total += unrestricted
        # Resolve overlapping translates by taking the smallest valid center.
        cells = Counter()
        for y, mass in law.items():
            centers = [y ^ t for t in offsets if y ^ t in code]
            if centers:
                cells[min(centers)] += mass
        # Any proper prefix of an independent r-tuple spans at most 2^(r-1)
        # centers. The tail after removing the largest list is always available.
        tail = sum(sorted(cells.values(), reverse=True)[1 << (r - 1):])
        assert tail**r <= rank_mass(cells, r) <= unrestricted
    inclusion = prod(F((1 << k) - (1 << j), (1 << N) - (1 << j)) for j in range(r))
    mean = total / len(spaces)
    assert mean == inclusion * rank_mass(weights, r)
    assert mean <= F(len(offsets), 1 << (N - k))**r
    print(f"Weighted rank and list bounds: {len(spaces)} subspaces, k={k}, r={r}")
    print(f"Independent tuple inclusion probability: {inclusion}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    distribution = check_reservoir()
    check_flips(distribution)
    for rank in (2, 3):
        check_rank(distribution, rank)
