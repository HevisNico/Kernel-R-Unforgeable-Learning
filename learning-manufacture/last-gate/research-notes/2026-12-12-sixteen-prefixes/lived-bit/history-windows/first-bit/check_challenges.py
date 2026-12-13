"""Compile the actual ternary challenges for a two-bit unique witness."""
from itertools import product
from frames import challenge_board, read, models
from spectrum import dot


def verify(block):
    x, y = block.bit(), block.bit()
    block.require(block.conjunction(x, block.negate(y)))
    return (x, y)


def main():
    word = (1, 0, 1)
    domain = list(product(range(3), repeat=len(word)))
    data = {}
    for r, s in product(domain, repeat=2):
        board, (a, b) = challenge_board(verify, r, s)
        (model,) = models(board)
        data[r, s] = model
        assert read(model, a) == (dot(word, r) + dot(word, s)) % 3
        assert read(model, b) == (dot(word, s) - dot(word, r)) % 3
    tests = 0
    for v, side in board.owner.items():
        for fixed in domain:
            # For fixed local challenge, all three residual masks occur.
            hits = [dot(word, q) for q in domain
                    if data[(fixed, q) if not side else (q, fixed)][v]]
            assert len(hits) == 9 and len(set(hits)) == 1
            tests += 1
    print(f"{len(data)} challenge pairs, {board.n} exact-one variables, {len(board.rows)} rows.")
    print(f"All {tests} conditional tests are equalities to one remote residue.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
