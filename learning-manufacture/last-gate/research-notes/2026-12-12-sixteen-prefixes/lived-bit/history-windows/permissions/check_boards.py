"""Separate exact-one, physical replay and answer-label tests."""
from itertools import product
from boards import (CELLS, board, pins, rotate, signature, zero_certificate,
                    orientations_for, two_rows)
from frames import models
from history_windows import replay
from prune import satisfies
from check_physical import replay_bits


def all_small_masks():
    controls = 0
    for bans in range(16):
        matrix, n = two_rows((bans,))
        expected = 0 if bans & 5 and bans & 10 else 1
        possible = {k for k, cnf in matrix.items()
                    if any(satisfies(cnf, v) for v in product((0, 1), repeat=n))}
        assert possible == {CELLS[expected]}
        g = board((bans,))
        if bans == 0:
            reference = signature(g)
        assert reference == signature(g)
        controls += len(g.info.literals)*2
    print('16 four-point masks. Static exclusions for', controls, 'signed answers.')


def replay_one():
    masks = (3,)
    g = board(masks, light=False)
    word = zero_certificate(masks)
    saved = []
    for side in (0, 1):
        ref = g.info.board.reference(side)
        assert replay(ref)[0] == g.info.board.universe
        assert replay(ref[:-1])[0] == g.info.board.universe - g.info.board.last
    for pair in product((0, 1), repeat=2):
        (model,) = models(g.net, pins(g, 0, 0, word, pair))
        decisions = orientations_for(g, model)
        rec = replay_bits(g.info, decisions)
        saved.append((decisions, rec))
    size = len(g.info.board.universe)
    del g
    for bans in (7, 11, 15):
        h = board((bans,), light=False)
        for decisions, rec in saved:
            assert replay_bits(h.info, decisions) == rec
        del h
    print('Single varying mask:', size, 'ports. Four orientations replayed on all',
          'four extensions including the initial board.', len(rec), 'gains each.')


def early_bit():
    # Keep one base word. Open just the j-th group by permitting its first row.
    masks = (3, 12, 6, 9)*2
    word = zero_certificate(masks)
    observed = []
    for j, (a, b) in enumerate(CELLS):
        changed = list(masks)
        if j:
            changed[j-1] = 10
        g = board(tuple(changed))
        bits = (0, 1, 0) + word[3:] if j else word
        (model,) = models(g.net, pins(g, a, b, bits))
        lit = g.info.literals[g.early]
        assert lit > 0
        observed.append(int(model[lit]))
        assert observed[-1] == int((a+b+(a != 0)) % 3 == 0)
    assert observed == [1, 0, 0, 0, 1, 0, 1, 0, 0]
    print('Early gain minus two by winning cell:', observed, 'Six single changes flip it.')


def all_eight():
    masks = (3, 12, 6, 9)*2
    word = zero_certificate(masks)
    tests = total = 0
    for shift in CELLS:
        g = board(masks, shift)
        ref = signature(g)
        a, b = rotate(CELLS[0], shift)
        (model,) = models(g.net, pins(g, a, b, word, (1, 0)))
        gains = [int(model[abs(lit)] == (lit > 0)) for lit in g.info.literals.values()]
        total += len(gains)
        del g
        h = board((15,)*8, shift)
        assert ref == signature(h)
        assert all(sum(model[abs(v)] == (v > 0) for v in row) == 1 for row in h.net.rows)
        assert gains == [int(model[abs(lit)] == (lit > 0)) for lit in h.info.literals.values()]
        tests += 1
        del h
    print('All eight varying masks:', tests, 'rotations. Kept exact-one assignments and',
          total, 'labelled first gains after erasing all permissions.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    all_small_masks()
    replay_one()
    early_bit()
    all_eight()
