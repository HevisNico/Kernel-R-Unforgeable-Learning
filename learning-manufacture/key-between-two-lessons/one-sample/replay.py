"""Verify the stored gate measurements and replay their transition table."""
from collections import defaultdict
from pathlib import Path
from random import Random
from statistics import mean
import csv
import math
import sys
from plan import RUNS, schedule
from agreement import rank, take, recover


def read(folder, file):
    grouped = defaultdict(list)
    with (folder/file).open(newline="") as stream:
        for record in csv.DictReader(stream):
            row = {k: v if k in ("run", "prep") else float(v) for k, v in record.items()}
            assert all(math.isfinite(v) for v in row.values() if isinstance(v, float))
            grouped[row["run"]].append(row)
    return grouped


def table(rows, flip):
    result = {}
    room, voltage = [], []
    previous = None
    for j, (v, (g, k)) in enumerate(zip(rows, schedule(flip), strict=True)):
        assert (v["trial"], v["gap_us"], v["label"]) == (j, g, k)
        assert v["private_ok"] == 1
        a, b = v["on_us"], v["off_us"]
        left, right = v["eval_start_us"], v["eval_end_us"]
        assert abs(a-v["fire_us"]) < .01 and 0 < a < b
        assert abs(left-11.7) < .01 and abs(right-11.9) < .01
        expected = int(k in (1, 2))
        guard = left-b if k == 0 else a-right if k == 3 else min(left-a, b-right)
        room.append(guard)
        assert v["low_V"] <= v["read_V"] <= v["high_V"]
        voltage.append(v["low_V"]-.9 if expected else .9-v["high_V"])
        measured = int(v["read_V"] > .9)
        assert measured == v["bit"] == expected
        if previous is not None:
            result[previous, k] = measured
        previous = k
    assert min(room) > 0 and min(voltage) > 0 and len(result) == 16
    return result, min(room), min(voltage)


def gate_replay(transition, people, draws):
    # Reuse 16 binary decisions, with no analogue history beyond a label.
    # This tests the interface only. Each link starts after a nominal 00.
    rnd = Random(690000+people)
    words = []
    for i in range(people):
        a = rnd.getrandbits(draws) & rnd.getrandbits(draws)
        if i % 2:
            a ^= (1 << draws)-1
        word = take(rank(a, draws), 256)
        assert word is not None
        words.append(word)
    replies = []
    for other in words[1:]:
        last = 0
        public = 0
        for j in range(256):
            label = ((words[0] >> j) & 1)+2*((other >> j) & 1)
            public |= transition[last, label] << j
            last = label
        replies.append(public)
    assert len({recover(x, i, replies, 256) for i, x in enumerate(words)}) == 1


def main(folder):
    data = read(folder, "readings.csv")
    pairs = read(folder, "contrasts.csv")
    assert set(data) == set(RUNS) and set(pairs) == {"learner", "fixed"}
    print("run        flags   guard us    margin V    receiver nJ    bus nJ")
    for run, (_, flip) in RUNS.items():
        rows = data[run]
        tr, guard, margin = table(rows, flip)
        for args in ((2, 739), (6, 745)):
            gate_replay(tr, *args)
        print(f"{run:10} 17/17    {guard:7.4f}    {margin:.6f}    "
              f"{mean(r['load_nJ'] for r in rows):10.4f}    {mean(r['bus_nJ'] for r in rows):8.4f}")
    for first, second in (("learner", "opposite"), ("fixed", "inverse")):
        a, b = data[first], data[second]
        assert len({v["prep"] for v in pairs[first]}) == 1
        for u, v, w in zip(a, b, pairs[first], strict=True):
            assert u["label"]+v["label"] == 3 and u["bit"] == v["bit"]
            assert u["trial"] == v["trial"] == w["trial"] and w["peak_nA"] >= 0
        for equal in (True, False):
            peak = max(w["peak_nA"] for u, w in zip(a, pairs[first])
                       if (u["bit"] == 0) == equal)
            print(first, "equal" if equal else "split", f"max bus difference {peak:.4f} nA")
    assert sum(map(len, data.values())) == 119
    print("PASS  119 flag and private read checks, 34 complemented pairs")
    print("PASS  Each transition table gives agreement for two and six readers in digital replay")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent)
