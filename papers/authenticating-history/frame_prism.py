"""Exact finite and rational checks for frame-prism.md. Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

s = SimpleNamespace(**run_path(str(Path(__file__).with_name("same_disk.py"))))
C, L, U, G, h, exp, eps = s.C, s.L, s.U, s.G, s.h, s.E, s.EPS
WORDS = tuple(product((0, 1), repeat=4))
ZERO = (0, 0, 0, 0)
PATTERNS = tuple(w for w in product((0, 1), repeat=3) if sum(w) % 2 == 0)


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y, strict=True))


def edge(t):
    return add(t, t[1:] + t[:1])


def parity(x):
    return sum(x) % 2


def discrepancy(x, y, t):
    return add(add(x, y), edge(t))


def read_pair(first, later):
    # Cell i learned port first XOR i. Both cells now get port later.
    return tuple((first ^ i) == later for i in range(2))


def three_port_gate(a, c, b):
    # Separately justified below for fresh and isolated cells.
    return a and c and b


def two_input_gate(left, right):
    return three_port_gate(left, right, left)


def network(x, y, v0, v1):
    r = [read_pair(a, b) for a, b in zip(x, y, strict=True)]
    t = [read_pair(a, b) for a, b in zip(v0, v1, strict=True)]
    good = []
    for j in range(4):
        firings = [three_port_gate(r[j][a], t[j][b], t[(j+1) % 4][c])
                   for a, b, c in PATTERNS]
        assert sum(firings) <= 1
        good.append(any(firings))
    yes = two_input_gate(two_input_gate(*good[:2]), two_input_gate(*good[2:]))
    return tuple(int(not b) for b in good), yes


def algebra():
    classes = defaultdict(set)
    equal_parity = same = 0
    assert {edge(t) for t in WORDS} == {x for x in WORDS if not parity(x)}
    for x, y, t in product(WORDS, repeat=3):
        d = discrepancy(x, y, t)
        assert parity(d) == parity(x) ^ parity(y)
        equal_parity += int(parity(x) == parity(y))
        same += int(d == ZERO)
        classes[parity(x), d].add((x, y, t))
        for v0 in WORDS:
            assert network(x, y, v0, add(v0, t)) == (d, d == ZERO)
    assert (len(classes), equal_parity, same) == (32, 2048, 256)
    for members in classes.values():
        x, y, t = min(members)
        orbit = {(add(x, edge(a)), add(y, edge(b)), add(t, add(a, b)))
                 for a, b in product(WORDS, repeat=2)}
        assert members == orbit and len(orbit) == 128
    print("4096 records: 32 classes of 128. Equal parity 2048, all four equalities 256.")
    print("35-cell Boolean wiring: 65536 cases including every starting frame.")


def information():
    for x, y in product(WORDS, repeat=2):
        matches = sum(discrepancy(x, y, t) == ZERO for t in WORDS)
        assert matches == (2 if parity(x) == parity(y) else 0)
    signatures = {tuple(discrepancy(x, y, t) == ZERO
                        for x, y in product(WORDS, repeat=2)) for t in WORDS}
    assert len(signatures) == 8
    for mask in WORDS:
        choices = defaultdict(set)
        for t in WORDS:
            choices[tuple(b for b, keep in zip(t, mask, strict=True) if keep)].add(edge(t))
        assert {len(values) for values in choices.values()} == {2**min(3, 4-sum(mask))}
    print("Transport: eight distinct decision columns. Raw readings 0..4 leave 8,8,4,2,1.")


def matching():
    # A finite check of the identification condition, separate from the cells.
    perms = list(permutations(range(3)))
    counts = Counter()
    for graph in product((0, 1), repeat=9):
        n = sum(all(graph[3*i+p[i]] for i in range(3)) for p in perms)
        counts[min(n, 2)] += 1
    assert counts == {0: 265, 1: 150, 2: 97}
    for words in product(WORDS, repeat=3):
        n = sum(all(words[i] == words[p[i]] for i in range(3)) for p in perms)
        assert n == prod(factorial(k) for k in Counter(words).values())
    print("512 three-by-three graphs: 265 impossible, 150 unique, 97 ambiguous.")
    print("Multiplicity formula: all 4096 ordered triples of four-bit words.")


def cells():
    s.cell_bounds()
    assert (L*h(1)).hi < Q(".168")
    assert (L*h(1)*exp("-7.5")).hi < eps.lo
    assert (eps+(C+L)*h(1)).hi < Q(".837")
    assert (eps+(C+U)*h(".720")).hi < Q(".9") < ((C+U)*h(".725")).lo
    err = Q(".001")
    assert Q(".715") < Q(".720")-err and Q(".725")+err < Q(".730")
    early, late = Q(".715")-err, Q(".730")+err
    assert (early, late) == (Q(".714"), Q(".731"))
    assert Q("13.01")-err > 13 and Q("1.31")-err > Q("1.30")
    assert 13-(1+s.b.D/s.Box(".08")).hi > Q(".151")
    assert Q(".15")/Q(".997") < Q(".151")
    assert Q("1.255") < Q("1.30")
    assert (G*h(".46")).lo > Q(".9") and Q(".46") < early < late < 1
    print("Clean pair: FIRE in (0.720, 0.725). Raised centre: FIRE before 0.46.")

    # Three layers. One full unit of link delay per layer.
    assert Q("1.31")+err+Q(".35") < 1+Q(".666")
    assert 8*2 + 4*len(PATTERNS) + 3 == 35
    assert (C+L).hi*h(1).hi < Q(".9")
    assert ((C+2*L)*h(".666")).hi < Q(".9") < ((C+2*L)*h(".667")).lo
    for _ in range(3):
        spread = late-early
        assert Q(".667")+spread < 1
        assert Q(".042")+spread < Q(".666")
        assert Q("1.255")+spread < Q(".666")+Q("1.83")
        early += 1+Q(".666")
        late += 1+Q(".667")
    assert (early, late) == (Q("5.712"), Q("5.732"))
    print("Full coincidence on an accepted input frame: final FIRE in (5.712, 5.732).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    algebra()
    information()
    matching()
    cells()
