"""Two omission passes for the hidden-sign experiment. Run with python3 -B signs.py."""
from itertools import combinations, product

from check import build, covers, expected, replay


def plan(unsigned):
    """Probe the first occurrence at each clause port, then the second if present."""
    rounds = [([], set()), ([], set())]
    for j, clause in enumerate(unsigned):
        for k in range(len(clause)):
            use_h = len(clause) == 3 and k > 0
            colour = int(k == (2 if len(clause) == 3 else 1))
            slots, drop = rounds[colour]
            s = f"{j}.{k}"
            slots.append((j, k))
            drop.update({("H" if use_h else "M") + str(j), "Z" + s, "F" + s})
    return [(slots, drop) for slots, drop in rounds if slots]


def decode(unsigned, oracle):
    output = [list(c) for c in unsigned]
    for slots, drop in plan(unsigned):
        log = dict(oracle(drop))
        for j, k in slots:
            if not log[f"Q{j}.{k}"]:
                output[j][k] *= -1
    return tuple(map(tuple, output))


def force(v):
    # Force the signed literal v. The marked variable is x=1.
    return ((v, 1), (v, -1))


def link(v):
    # v iff x
    return ((-v, 1), (v, -1))


def adversary(drop):
    # The first clause uses y=2 and z=3. If Q0.0 can write, let it mask z.
    if {"M0", "Z0.0"} <= drop and "Q0.0" not in drop:
        for y, owner in ((2, "F0.0"), (-2, "P0.0.0")):
            if owner in drop:
                return [((y, b*3),) + force(-y) + link(3) for b in (-1, 1)]
    # Q0.0 cannot write for either sign. Vary only the sign of y.
    return [((b*2, 3),) + link(2) + force(-3) for b in (-1, 1)]


def layout(f):
    return tuple(tuple(map(abs, c)) for c in f)


def one_pass():
    controls = ("M0", "Z0.0", "P0.0.0", "F0.0", "Q0.0")
    count = 0
    for flags in product((0, 1), repeat=len(controls)):
        drop = {t for t, b in zip(controls, flags) if b}
        f, g = adversary(drop)
        assert layout(f) == layout(g) == ((2, 3), (2, 1), (2, 1), (3, 1), (3, 1))
        assert expected(3, f, 1) == {0} and expected(3, g, 1) == {1}
        left, orders = build(3, f, 1)
        right, others = build(3, g, 1)
        assert orders == others and left.keys() == right.keys()
        changed, = [j for j in left if left[j] != right[j]]
        assert changed in ("Q0.0", "Q0.1")
        for order in orders:
            assert replay(left, order) == replay(right, order)
            assert replay(left, order, drop) == replay(right, order, drop)
            # Later omissions cannot expose a difference. All later supports agree.
            w, _ = replay(left, order[:order.index(changed)], drop)
            assert changed in drop or (w & left[changed] and w & right[changed])
        for b, lessons in enumerate((left, right)):
            universe = frozenset.union(*lessons.values())
            reduced = {j: w for j, w in lessons.items() if j != "D"}
            assert {int("A1" in cover) for cover in covers(reduced, universe)} == {b}
        count += 1
    print(f"One-pass obstruction. {count} local omission masks. Opposite forced bits in every case.")


def two_passes():
    clauses = [tuple(i*s for i, s in enumerate(row, 1) if s)
               for row in product((-1, 0, 1), repeat=3)]
    count, tests, total = 0, 0, 0
    for size in range(4):
        for f in combinations(clauses, size):
            unsigned = layout(f)
            assert len(plan(unsigned)) <= 2
            count += 1
            total += sum(map(len, f))
            for x in (1, 2, 3):
                lessons, orders = build(3, f, x)
                for order in orders:
                    def oracle(drop):
                        return replay(lessons, order, drop)[1]
                    assert decode(unsigned, oracle) == f
                    tests += 1
    print(f"Two passes or fewer. {count} signed formulas. {total} recovered incidences.")
    print(f"Both openings checked. {tests} marked recordings. All match.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    one_pass()
    two_passes()
