"""Finite controls for the moving-address argument. No SAT oracle is inferred."""
from fractions import Fraction
from itertools import product
from math import isclose, sqrt
from random import Random

from spectrum import dot, exact_mass, heavy, recover

EVENTS = list(product(range(2), range(3), range(2)))


def phase(word, r, s, side):
    a, b = dot(word, r), dot(word, s)
    return ((a if side == 0 else -a) + b) % 3


def controls(word):
    # The second binary digit is zero in this control. A public flag therefore
    # changes the selected address independently of the actual phase.
    assert word[1] == 0

    def blind(r, s, tape):
        return 0, 0, 0

    def moving(r, s, tape):
        side = (r[1] + s[1] + tape) % 2
        colour = (r[1] + 2 * s[1]) % 3
        # The positive control intentionally uses the answer on 1/3 of trials.
        if (r[1] - s[1]) % 3 == 0:
            return side, colour, int(phase(word, r, s, side) == colour)
        return side, colour, 0

    return blind, moving


def experiment(word, select, expected):
    d = len(word)
    vectors = list(product(range(3), repeat=d))
    wins = base3 = 0
    for r, s, tape in product(vectors, vectors, range(2)):
        side, colour, truth = select(r, s, tape)
        wins += ((phase(word, r, s, side) == colour) == truth)
        base3 += 1 if truth else 2
    total = 2 * len(vectors)**2
    score = Fraction(wins, total)
    assert score == expected
    # Sum per-event covariance exactly. Conditioning on the answer itself
    # would bias the remote challenges, so every call remains in the domain.
    numerator = 0
    modsum = 0.0
    for event, fixed, tape in product(EVENTS, vectors, range(2)):
        side, colour, truth = event

        def g(other):
            r, s = (fixed, other) if side == 0 else (other, fixed)
            return int(select(r, s, tape) == event)

        residue = (colour - dot(word, fixed) if side == 0 else dot(word, fixed) - colour) % 3
        for other in vectors:
            numerator += g(other) * (2 * truth - 1) * (3 * (dot(word, other) == residue) - 1)
        modsum += sqrt(exact_mass(g, d, word))
    assert 3 * wins - base3 == numerator
    assert score - Fraction(base3, 3 * total) <= 2 * modsum / (3 * len(vectors) * 2) + 1e-10
    print(f"{select.__name__}: {score} correct over {total} challenge/tape choices. Covariance checked.")


def main():
    word = (1, 0, 1)
    blind, moving = controls(word)
    experiment(word, blind, Fraction(2, 3))
    experiment(word, moving, Fraction(7, 9))
    rng = Random(260613)
    verify = lambda assignment: assignment == word[:-1]
    assert recover(3, EVENTS, 1/9, moving, verify, rng, tape_bits=1, exact=True) == word[:-1]
    assert recover(3, EVENTS, 1/9, moving, lambda _: False, rng, tape_bits=1, exact=True) is None
    print("Moving address: recovered 10 by exact prefix search. Reject-all verifier accepted nothing.")

    def plane(x):
        return int(dot(word, x) == 1)

    for k in range(4):
        total = sum(exact_mass(plane, 3, a) for a in product(range(3), repeat=k))
        assert isclose(total, 1/3)
    expected = {(0, 0, 0), word, (2, 0, 2)}
    for exact in (True, False):
        assert set(heavy(plane, 3, 0.30, rng, exact=exact)) == expected
    print("Exact and sampled prefix energy searches agree on a ternary plane.")
    print("All checks passed.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
