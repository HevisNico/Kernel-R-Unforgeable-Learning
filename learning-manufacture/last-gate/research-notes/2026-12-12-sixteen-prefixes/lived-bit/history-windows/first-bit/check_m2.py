"""Integration with the M2 compiler in the parent directory."""
import sys
from pathlib import Path
from itertools import product
from frames import example, models

if len(sys.argv) > 2 or not __debug__:
    raise SystemExit("Run python3 -B check_m2.py [history-windows] with assertions")
win = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
sys.path.insert(0, str(win))
from partial import layout
from check_windows import raw_covers
from history_windows import replay

data = list(product(range(2), repeat=2))
records = {}
observed = set()
total = 0
for i, j in product(range(4), repeat=2):
    net, _ = example(data[i], data[j])
    (target,) = models(net)
    info = layout(net.n, net.rows)
    board = info.board
    for bit in (0, 1):
        end, increments = replay(board.reference(bit))
        assert end == board.universe and increments[-1] == 1
        assert replay(board.reference(bit)[:-1])[0] == board.universe - board.last
    (bits,) = raw_covers(board)
    end, gains = replay(board.repaired_order(bits))
    assert end == board.universe and gains[-2:] == (0, 0)
    assert all(gains[:-2:2]) and not any(gains[1:-2:2])
    readings = gains[2:-2:6]
    records[i, j] = readings
    assert len(readings) == len(info.fixed) + len(info.literals)
    assert all(sum(gains[k:k+6]) == 7 for k in range(2, len(gains)-2, 6))
    assert all(readings[k] == v for k, v in info.fixed.items())
    for k, literal in info.literals.items():
        assert readings[k] == 2 + int(target[abs(literal)] == (literal > 0))
        assert target[abs(literal)] == (info.decode(k, readings[k]) > 0)
    observed.add((len(info.fixed), len(info.literals), len(board.universe)))
    total += len(readings)
assert len(observed) == 1
for pos in range(len(readings)):
    values = {r[pos] for r in records.values()}
    assert (len(values) == 1) == (pos in info.fixed)
print(f"16 M2 boards, 32 reference histories, 16 unique writer sets, {total} gains.")
print("Fixed positions, literal positions, ports:", next(iter(observed)))
print("All nonfixed positions vary across the 16 inputs.")

# A smaller set of bit-product challenges also goes through the full M2 map.
from check_challenges import verify
from frames import challenge_board, read
from spectrum import dot

word = (1, 0, 1)
pairs = [((0, 0, 0), (0, 0, 0)), ((1, 2, 0), (2, 1, 2)),
         ((2, 0, 2), (0, 2, 1)), ((0, 1, 1), (2, 2, 1))]
for r, s in pairs:
    net, (a, b) = challenge_board(verify, r, s)
    (target,) = models(net)
    info = layout(net.n, net.rows)
    board = info.board
    (bits,) = raw_covers(board)
    final, trace = replay(board.repaired_order(bits))
    assert final == board.universe and trace[-2:] == (0, 0)
    gains = trace[2:-2:6]
    assert all(gains[k] == v for k, v in info.fixed.items())
    assert all(gains[k] == 2 + (target[abs(v)] == (v > 0)) for k, v in info.literals.items())
    assert read(target, a) == (dot(word, r) + dot(word, s)) % 3
    assert read(target, b) == (dot(word, s) - dot(word, r)) % 3
print(f"{len(pairs)} extra challenge boards, {len(board.universe)} ports per board, all gains checked.")
