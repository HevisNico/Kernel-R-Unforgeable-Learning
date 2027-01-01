"""Exact examples and bounds for whole-handoff.md. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

CELL = SimpleNamespace(**run_path(str(Path(__file__).with_name("read_bounds.py"))))
COST, RESERVE = Q(".01"), Q(".101")
SIDE = 8
COUNT = SIDE**2
ZERO = (0, 0, 0, 0)
SIGNS = (1, 1, 1, 1)
WITNESS = tuple(-s for s in SIGNS)


def budget():
    assert (Q("1.5")*Q("1.003")*CELL.lm).hi < Q("16.79")
    cap = RESERVE+Q(".06")**2*Q("16.79")*Q("1.02")/4
    assert cap == Q(".11641322") < Q(".117") < 12*COST
    assert 2*Q(22, 7)/128 < Q(".05")
    assert Q(".117") < (Q(".4")-Q(".05"))**2
    assert Q(".11")-Q(".11")**3/6 > Q(".1")
    assert Q(".4")+2*Q(".11") < 3
    assert 58-6-11 == 41 > COUNT//2 and 58-25 == 33 > COUNT//2
    print("Stored energy <= 0.11641322. At most 11 unit costs at once.")


def grid(frame):
    assert len(frame) == len(set(frame)) == COUNT
    bonds = set()
    for i, j in product(range(SIDE), repeat=2):
        here = frame[i*SIDE+j]
        for x, y in ((i+1, j), (i, j+1)):
            there = frame[(x % SIDE)*SIDE+y % SIDE]
            bonds.add(tuple(sorted((here, there))))
    assert len(bonds) == 128
    return bonds


def cuts():
    # For given row sizes, nest left-aligned runs and order by size.
    # This attains both the horizontal and vertical lower bounds.
    edges = grid(list(range(COUNT)))
    table = [999]*(COUNT+1)
    profiles = 0
    for widths in combinations_with_replacement(range(SIDE+1), SIDE):
        size = sum(widths)
        lower = 2*sum(0 < w < SIDE for w in widths)+2*(widths[-1]-widths[0])
        occupied = {i*SIDE+j for i, w in enumerate(widths) for j in range(w)}
        exact = sum((x in occupied) != (y in occupied) for x, y in edges)
        assert lower == exact
        table[size] = min(table[size], lower)
        profiles += 1
    assert table == table[::-1] and max(table) < 999
    assert table[:7] == [0, 4, 6, 8, 8, 10, 10]
    assert min(table[7:58]) == 12 and profiles == 12870
    print(f"{profiles} row profiles. Minimum boundary for 7..57 sockets is 12.")


def all_bonds(frames):
    bonds = set().union(*(grid(frame) for frame in frames))
    assert len(bonds) == 128*len(frames)
    return bonds


def potential(edges, rings):
    # Regular patterns have zero horizontal cost. For the two types of
    # unequal neighbours used below, 1.19 encloses 4^(1/8) from above.
    assert Q("1.19")**8 > 4
    charge = Q(0)
    for x, y in edges:
        differences = [abs(a-b) for a, b in zip(rings[x][1], rings[y][1])]
        assert max(differences) <= 1
        if sum(differences) == 1:
            charge += COST
        elif sum(differences):
            assert sum(differences) == 4
            charge += Q("1.19")*COST
    return charge


def switch(frames, rings, replacement, updates, expected):
    old, new = all_bonds(frames), all_bonds(replacement)
    assert set(rings) == set().union(*map(set, replacement))
    intact = {(x, y) for x, y in old & new if x not in updates and y not in updates}
    changes = len(old-new), len(updates)
    assert changes == expected
    assert potential(old, rings) <= RESERVE
    opened = sum(changes)*COST+potential(intact, rings)
    assert opened <= RESERVE
    rings.update(updates)
    assert len({name for name, _ in rings.values()}) == len(rings)
    assert potential(new, rings) <= RESERVE
    frames[:] = replacement


def word(frame, rings):
    ((label, n),) = Counter(rings[x][1] for x in frame).most_common(1)
    assert n >= 58
    return label, n


def handoff():
    # Procedural names track physical pieces for the assertions only.
    frames = [list(range(i*COUNT, (i+1)*COUNT)) for i in range(3)]
    rings = {x: (x, label) for frame, label in zip(frames, (WITNESS, ZERO, SIGNS))
             for x in frame}
    old_witness = set(frames[0])
    x, y = frames[0][0], frames[1][0]
    for n in (63, 64):
        switch(frames, rings, frames, {x: rings[y], y: rings[x]}, (0, 2))
        assert word(frames[0], rings) == (WITNESS, n)
        assert word(frames[1], rings) == (ZERO, n)
        if n == 63:
            assert rings[y] == (x, WITNESS)
    print("A genuine ring changes frames. Both keep 63 votes, then recover all 64.")
    for j in range(COUNT):
        updated = [frame[:] for frame in frames]
        x, y = frames[0][j], frames[1][j]
        updated[0][j], updated[1][j] = y, x
        copies = {y: (3*COUNT+j, WITNESS), x: (4*COUNT+j, ZERO)}
        switch(frames, rings, updated, copies, (8, 2))
        assert word(frames[0], rings) == (WITNESS, COUNT)
        assert word(frames[1], rings) == (ZERO, COUNT)
        assert word(frames[2], rings) == (SIGNS, COUNT)
        assert len(old_witness.intersection(frames[0])) == COUNT-j-1
    assert set(frames[1]) == old_witness
    assert old_witness.isdisjoint(name for name, _ in rings.values())
    print("64 steps. Every original witness socket moved, every original ring removed.")
    patch = {frames[1][i*SIDE+j]: (5*COUNT+i*SIDE+j, (1, 0, 0, 0))
             for i, j in product(range(2), range(3))}
    switch(frames, rings, frames, patch, (0, 6))
    assert word(frames[1], rings) == (ZERO, 58)
    assert potential(all_bonds(frames), rings) == 10*COST
    print("A 2 by 3 patch costs 0.10 and attains 58 votes.")


def choice():
    assert (Q("1.8")*CELL.h(".666")).hi < Q(".9") < (Q("1.8")*CELL.h(".667")).lo
    start = Q(".666")+Q("5.57")
    stop = Q(".667")+Q("5.57")+Q(".042")
    assert start == Q("6.236") and stop == Q("6.279")
    assert 163+stop < 200+start
    print("Two possible first returns. MARK windows (169.236,169.279) and (206.236,206.279).")
    cases = 0
    for k in range(2, 10):
        for j in range(17):
            delta = Q(j, 16)
            laws = [[(1-delta)/k+delta*(i == x) for x in range(k)] for i in range(k)]
            assert all(sum(law) == 1 and min(law) >= 0 for law in laws)
            variation = max(sum(abs(a-b) for a, b in zip(p, q))/2
                            for p, q in product(laws, repeat=2))
            assert variation == delta
            assert min(law[i] for i, law in enumerate(laws)) == (1+(k-1)*delta)/k
            cases += 1
    print(f"Sharp probability bound attained in {cases} rational examples.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    budget()
    cuts()
    handoff()
    choice()
