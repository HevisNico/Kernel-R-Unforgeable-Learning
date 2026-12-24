"""Reproduce the burst timing bounds, then inspect generated layouts and truth tables."""
from fractions import Fraction as Q
import bounds
from bounds import A, HIGH, K, LOW, RES, T, ehi, gain, hl, hu
from burst import calibrated_delay, collector_plan, compile_bursts
from front import Link, build
from check import subsets


# Elapsed times in thousandths. Each row gives the center, two-port lower,
# single-port lower, single-port upper and minimum safe age of the last tail.
TIMING = {"or": (4000, 87, 190, 196, 500),
          "or12": (3200, 112, 250, 260, 400),
          "or13": (2800, 130, 300, 311, 340)}


def endpoints():
    for row in TIMING.values():
        g, early, alone, late, age = [Q(x, 1000) for x in row]
        assert RES + 2*g*HIGH*hu(early) < T
        assert RES + g*HIGH*hu(alone) < T < g*LOW*hl(late)
        assert g*HIGH*ehi(-A*age)*hu(1-age) < Q(".882")
    low, high = gain(".925")
    assert RES + high*(hu(1) + hu(".03")) < T
    assert low*(hl(".30") + min(hl(".30"), hl("2.29"))) > T
    assert T * ehi(-K * 19) < RES
    assert T * ehi(-K * Q("18.30")) < RES
    print("PASS  collector, post-reopen tail, alignment and reuse inequalities")


def check_tree(m):
    """The root sees a path from the first line. Inside the tree allow any line."""
    lo, hi = 0, 0
    for kind, center, lower in collector_plan(m):
        g, early, alone, late, age = TIMING[kind]
        assert Q(str(center)) == Q(g, 1000) and lower == early
        skew = 290 + hi + 10 - lo
        # If skew > .83, the earlier port alone must already have fired.
        assert late < 830 and skew + age < alone + 1830
        lo += early
        hi += late + 10
    assert hi - lo <= 1658 and hi <= 2857
    assert lo + 300 < lo + 310 and hi + 330 - lo <= 1990
    assert 310 + 30 == 340 and 330 + 300 <= 340 + 290
    assert hi + 330 + 1000 < 5000 and 290 + hi + 1000 < 5000
    assert 24000 + lo - hi >= 22300
    return lo, hi


def inspect_tree(net):
    # Check every wire and every unary pad in the generated collector and aligners.
    layer = list(net.inputs)
    index = 0
    lo, _ = check_tree(len(layer))
    for kind, _, _ in collector_plan(len(layer)):
        children = layer
        layer = []
        for i in range(0, len(children), 2):
            c = net.cells[index]
            assert c.kind == kind
            assert c.links == tuple(Link(src, 0, .01) for src in children[i:i+2])
            layer.append(index)
            index += 1
    root, = layer
    assert net.clock == Link(root, .34, 0)
    for name in net.inputs:
        c = net.cells[index]
        assert c.kind == "align"
        assert c.links == (Link(name, lo/1000, .01), Link(root, .31, .02))
        assert net.data[name] == Link(index, 0, 0)
        index += 1
    assert index == net.core


def check_calibrated():
    # For each ordered comparison the reference x may be late by the burst width.
    assert 300 + 200 < 670
    assert 290 + 680 + 1000 < 190 + 1830
    assert 1300 - (300 + 200 + 10) >= 790
    assert 1320 - (670 + 190) <= 460
    assert 2920 - (1300 + 200) <= 1450
    assert 290 + 2920 + 1000 < 5000
    # One single-input merge adds .22 plus at most .20/height.
    assert 24000 - 280 - 200 >= 22300
    assert 24000 - 280 - 200 - 200 > 13000
    assert 200 + 10 <= 300

    # Check the numerical trim on both endpoint gains. The proof assumes
    # the installed total delay lies in the prescribed interval.
    for h in (1, 12, 100, 1000):
        for g in (3.988, 4.012):
            pad = Q(str(calibrated_delay(g)))
            slack = min(Q(".01"), Q(".20")/h) / 4
            assert Q(str(g))*hu(Q(".22") - pad - slack) < T
            assert Q(str(g))*hl(Q(".22") - pad + slack) > T
    print("PASS  local selection, merge spacing and sample trim checks")


def inspect_rows(net):
    """Trace every calibrated row backwards, including the clock on each retimer."""
    names = set(net.inputs)
    height = (len(names)-1).bit_length()
    steps = (len(names)-2).bit_length()
    seen = set()

    def take(j, kind):
        assert 0 <= j < net.core and j not in seen
        seen.add(j)
        c = net.cells[j]
        assert c.kind == kind
        return c.links

    def sources(wire, x, depth):
        a, b = take(wire, "and")
        assert a == Link(a.src, 0)
        if not depth:
            assert b == Link(x, 2.90, .02)
            early, probe = take(a.src, "filter")
            assert probe == Link(x, 1.30, .02) and early == Link(early.src, 0)
            y, delayed = take(early.src, "or")
            assert delayed == Link(x, .67) and y == Link(y.src, 0)
            return [y.src]
        assert b == Link(x, 2+depth+.90, .02)
        # A padded child skips the raw AND. Its second link is the local reference.
        if net.cells[a.src].links[1].src == x:
            return sources(a.src, x, depth-1)
        left, right = take(a.src, "and")
        assert left == Link(left.src, 0) and right == Link(right.src, 0)
        return sources(left.src, x, depth-1) + sources(right.src, x, depth-1)

    def leaves(j, depth):
        if not depth:
            return [j]
        children = take(j, "merge")
        out = []
        for link in children:
            # The structural test supplies gain 4 on all merge ports.
            eps = min(Q(".01"), Q(".20")/height)
            delay, lag = Q(str(link.delay)), Q(str(link.lag))
            assert 4*hu(Q(".22") - delay) < T
            assert 4*hl(Q(".22") + eps - delay - lag) > T
            out.extend(leaves(link.src, depth-1))
        return out

    assert net.clock == Link(net.clock.src, 0, 0)
    assert sorted(leaves(net.clock.src, height)) == sorted(w.src for w in net.data.values())
    for x in names:
        w = net.data[x]
        assert w == Link(w.src, .22*height + .20, 0)
        assert sorted(sources(w.src, x, steps)) == sorted(names - {x})
    assert len(seen) == net.core


def prefix_truth(layout, event):
    """Only for the preprocessor. Use the pulse decisions proved in the note."""
    val = {name: name in event for name in layout.inputs}
    for j, node in enumerate(layout.cells[:layout.core]):
        inputs = [val[link.src] for link in node.links]
        if node.kind == "filter":
            # The OR's first port is the early veto. A pulse from it is rejected.
            pre = layout.cells[node.links[0].src]
            assert pre.kind == "or" and pre.links[0].delay == 0
            assert pre.links[1].delay == .67 and pre.links[1].src == node.links[1].src
            val[j] = all(inputs) and not val[pre.links[0].src]
        elif node.kind in ("and", "align"):
            val[j] = all(inputs)
        else:
            assert node.kind in (*TIMING, "merge")
            if node.kind == "merge":
                assert sum(inputs) <= 1
            val[j] = any(inputs)
    return val[layout.clock.src], {x for x, w in layout.data.items() if val[w.src]}


def inspect(n, policy):
    net = compile_bursts(n, policy, port_gain=lambda j, p: 4.)
    if policy == "binary":
        inspect_tree(net)
    else:
        inspect_rows(net)
    assert all(1 <= len(c.links) <= 2 for c in net.cells)
    for j, cell in enumerate(net.cells):
        for link in cell.links:
            assert link.delay >= 0 and link.lag >= 0
            if isinstance(link.src, str):
                assert link.src in net.inputs and link.src != "clock"
            else:
                assert 0 <= link.src < j

    # Independent splice check against the original front end.
    def expected(w):
        if isinstance(w.src, int):
            return Link(net.core + w.src, w.delay, w.lag)
        bridge = net.clock if w.src == "clock" else net.data[w.src]
        return Link(bridge.src, bridge.delay + w.delay, w.lag)

    cells, outputs, depth = build(n).expand()
    assert depth == net.depth and len(net.cells) == net.core + len(cells)
    for a, b in zip(cells, net.cells[net.core:]):
        assert a.kind == b.kind and a.bit == b.bit
        assert (expected(a.x), expected(a.y)) == b.links
    assert net.outputs == {k: expected(v) for k, v in outputs.items()}

    samples = [set(), {net.inputs[0]}, {net.inputs[-1]}, set(net.inputs[::2]), set(net.inputs)]
    for event in subsets(net.inputs) if n <= 3 else samples:
        tick, lines = prefix_truth(net, event)
        keep = policy != "calibrated" or len(event) == 1
        assert lines == (event if keep else set()) and tick == bool(lines)
    return len(net.cells)


if __name__ == "__main__":
    bounds.check()
    endpoints()
    for m in range(3, 8193):
        lo, hi = check_tree(m)
    try:
        collector_plan(8193)
    except ValueError:
        pass
    else:
        raise AssertionError("unapproved tree size")
    print(f"PASS  3..8192 lines, last root interval [{lo}, {hi}]/1000")
    check_calibrated()
    for policy in ("binary", "calibrated"):
        for n in (0, 1, 2, 3, 17):
            inspect(n, policy)
        print(f"PASS  {policy}: all 680 subsets through n=3, layouts n=0..3 and 17")
    for n in (1500, 4094):
        print(f"PASS  binary: n={n}, {inspect(n, 'binary')} cells, no clock input")
