"""When several witnesses count, a constant answer can have a very high score."""
from fractions import Fraction
from itertools import product

from frames import System, Stage, read, models, challenge_board
from spectrum import dot


def verify(stage):
    # All and only the two words 00 and 11 are legal witnesses.
    x, y = stage.bit(), stage.bit()
    stage.net.identify(x, y)
    return x, y


def direct_board(r, s):
    net = System()
    stages = []
    for side, coefficients in enumerate((r, s)):
        block = Stage(net, side)
        x, y = verify(block)
        a0, a1 = coefficients[-1], sum(coefficients) % 3

        def select(bit, if_zero, if_one):
            # A fixed template implementing a binary multiplexer using AND and NOT.
            neg, both = block.negate, block.conjunction
            left = both(neg(bit), block.bit(int(if_zero)))
            right = both(bit, block.bit(int(if_one)))
            return neg(both(neg(left), neg(right)))

        block.emit(select(x, a0 != 0, a1 != 0), select(y, a0 == 2, a1 == 2))
        stages.append(block)
    net.close(*stages)
    return net, [stage.u for stage in stages]


def main():
    domain = list(product(range(3), repeat=3))
    for name, compile_board, allowed, expected in [
        ("one verifier per stage", direct_board, ((0, 0), (1, 1)), Fraction(26, 27)),
        ("one verifier per coordinate", lambda r, s: challenge_board(verify, r, s),
         tuple(product(range(2), repeat=2)), Fraction(242, 243)),
    ]:
        hits = 0
        for r, s in product(domain, repeat=2):
            net, (u, v) = compile_board(r, s)
            solutions = list(models(net))
            assert len(solutions) == len(allowed) ** 2
            origins = sorted((read(m, u), read(m, v)) for m in solutions)
            left = [dot(r, w + (1,)) for w in allowed]
            right = [dot(s, w + (1,)) for w in allowed]
            assert origins == sorted(((a+b) % 3, (b-a) % 3) for a, b in product(left, right))
            # The proposed position and value are fixed before seeing either challenge.
            hits += any(m[u[0]] == 0 for m in solutions)
        score = Fraction(hits, len(domain)**2)
        assert score == expected
        print(f"{name}: blind existential score {score} ({hits}/{len(domain)**2}).")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
