"""Exhaustive small-state checks against a separate transcription of IState.stepL."""
from itertools import product
from front import build
import bounds


def encoding(cnt, done, eff):
    bits = {"done"+t: t in done for t in "ERF"}
    bits.update({"allow"+t: eff or t in done for t in "RF"})
    for i, c in enumerate(cnt):
        bits[f"first{i}"] = c >= 1
        bits[f"second{i}"] = c >= 2
        bits[f"q{i}"] = c >= 2 or "E" in done
    return bits


def reference(cnt, done, eff, active):
    cnt = list(cnt)
    out = set()
    if len(active) == 1:
        x, = active
        if x[0] in "ab":
            i = int(x[1:])
            if cnt[i] < 2:
                cnt[i] += 1
                out = {x, f"c{i}", "e"}
        elif x not in done:
            done = done | {x}
            if x == "E" and all(c >= 2 for c in cnt):
                eff = True
                out = {"d", "e", "w"} | {v+str(i) for v in "ab" for i in range(len(cnt))}
            elif x == "R" and eff:
                out = {"d"}
            elif x == "F" and eff:
                out = {"w", "e"}
    return encoding(cnt, done, eff), out


def subsets(items):
    return [frozenset(x for i, x in enumerate(items) if mask >> i & 1)
            for mask in range(1 << len(items))]


def exhaustive(n):
    net = build(n)
    events = subsets(net.inputs)
    count = 0
    for cnt, done, eff in product(product(range(3), repeat=n), subsets("ERF"), (False, True)):
        old = encoding(cnt, done, eff)
        for event in events:
            actual = net.step(old, event)
            expected = reference(cnt, done, eff, event)
            assert actual == expected, (cnt, done, eff, event, actual, expected)
            count += 1
    print(f"PASS  n={n}: {count} encoded state / line set pairs")


def schedule(inputs, cells, outputs, depth):
    """Propagate intervals conditional on a pulse, in hundredths of one time unit."""
    def units(t):
        k = round(100*t)
        assert abs(100*t-k) < 1e-8
        return k

    times = {key: (0, 29) for key in inputs}
    times["clock"] = (0, 0)
    choices = {}
    selectors = {cell.x.src for cell in cells if cell.kind == "filter"}

    def arrival(link):
        start, end = times[link.src]
        return start + units(link.delay), end + units(link.delay) + units(link.lag)

    for j, c in enumerate(cells):
        a, b = arrival(c.x), arrival(c.y)
        if c.kind == "filter":
            # The early and late ranges are disjoint, keep them separate.
            early, late = choices[c.x.src]
            delay = units(c.x.delay)
            extra = units(c.x.lag)
            assert b[0] - early[1] - delay - extra >= 79
            assert b[1] - late[0] - delay <= 46
            assert late[1] + delay + extra < b[0]
            times[j] = b[0]+20, b[1]+100
        elif c.y.src == "clock":
            assert c.kind == "and" and a[1] < b[0] and b[1]-a[0] <= 145
            times[j] = b[0]+10, b[1]+36
        elif j in selectors:
            assert c.kind == "or" and a[1]+20 < b[0]
            assert a[0]+19+183 > b[1]+100
            choices[j] = ((a[0]+19, a[1]+20), (b[0]+19, b[1]+20))
            times[j] = a[0]+19, b[1]+20
        else:
            start = min(a[0], b[0]) // 100 * 100
            assert max(a[1], b[1]) <= start + 30
            times[j] = start, start + {"or": 50, "and": 66, "reg": 80}[c.kind]
    for wire in outputs.values():
        lo, hi = arrival(wire)
        assert 100*depth <= lo <= hi <= 100*depth+29


def layout(n):
    net = build(n)
    cells, outputs, depth = net.expand()
    assert len(net.inputs) == 2*n + 3 and len(outputs) == 3*n + 3
    assert len(cells) == 2*len(net.gates) + len(outputs)
    assert sum(c.kind == "reg" for c in cells) == 3*n + 5
    assert len({c.bit for c in cells if c.kind == "reg"}) == 3*n + 5
    for i, c in enumerate(cells):
        for link in (c.x, c.y):
            assert link.delay >= 0
            if isinstance(link.src, int):
                assert 0 <= link.src < i
            else:
                assert link.src == "clock" or link.src in net.inputs
    assert len(cells) == 41*n + 45
    schedule(net.inputs, cells, outputs, depth)
    print(f"PASS  n={n}: {len(cells)} two-port cells, output slot {depth}")


if __name__ == "__main__":
    bounds.check()
    for n in range(4):
        exhaustive(n)
    for n in (0, 1, 2, 3, 17, 1500):
        layout(n)
