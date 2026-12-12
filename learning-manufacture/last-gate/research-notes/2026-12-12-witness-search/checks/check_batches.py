"""Independent finite tests for batch interactions. Use Python 3.10+."""
from itertools import combinations, permutations, product
from operator import and_, xor
from functools import reduce


def basis(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return tuple(pivots.values())


def differences():
    group = [p for p in permutations(range(5))
             if sum(a > b for a, b in combinations(p, 2)) % 2 == 0]
    assert len(group) == 60 and group[0] == tuple(range(5))
    products = [[group.index(tuple(p[j] for j in q)) for q in group] for p in group]

    def multiply(x, j):
        # Right multiplication by the j-th group element minus identity.
        return x ^ sum(1 << row[j] for i, row in enumerate(products) if x >> i & 1)

    space = [1]
    ranks = []
    for _ in range(3):
        space = basis(multiply(x, j) for x in space for j in range(1, 60))
        assert all(x.bit_count() % 2 == 0 for x in space)
        ranks.append(len(space))
    assert ranks == [59, 59, 59]
    print("Augmentation ranks", ranks)


def extraction():
    # A C3 model of (9)-(10) with seven nine-cell rows and supports of size <= 2.
    # Rows 0 and 1 share three cells. Their closure also captures row 2.
    rows = [set(range(9)), {0, 1, 2, *range(9, 15)}, {3, 4, 9, *range(15, 21)}]
    rows.extend({i, *range(21 + 8*i, 29 + 8*i)} for i in range(4))
    ids = range(7)
    sets = [frozenset(s) for i in range(8) for s in combinations(ids, i)]
    cells = {s: set().union(*(rows[j] for j in s)) for s in sets}
    assert all(len(cells[s]) > 6*len(s) for s in sets if s)
    supports = [s for s in sets if len(s) <= 2]
    closure = {}
    for s in supports:
        score = {t: 6*len(t) - len(cells[t] - cells[s]) for t in sets}
        best = max(score.values())
        k = frozenset().union(*(t for t in sets if score[t] == best))
        assert s <= k and score[k] == best
        closure[s] = k
    assert closure[frozenset({0})] == {0, 1, 2}
    assert all(closure[t] <= closure[s] for s, t in product(supports, repeat=2)
               if cells[t] <= cells[closure[s]])
    # This instance permits a private triple for each row.
    private = [sorted(r - set().union(*(u for u in rows if u != r)))[:3] for r in rows]
    assert all(len(p) == 3 for p in private)
    columns = [(s, tuple(zip(sorted(s), vals))) for s in supports
               for vals in product((1, 2), repeat=len(s))]
    assert len(columns) == 99

    def evaluate(x):
        return sum(1 << j for j, (_, mon) in enumerate(columns)
                   if all(x[i] == v for i, v in mon))

    # Offsets model the prescribed products. Keep each mixed difference as
    # a row in coefficient space. Solve all 99 unit right-hand sides at once.
    for offset in product((0, 1), repeat=3):
        start = list(offset) + [0]*4
        system = {}
        for s, mon in sorted(columns, key=lambda a: -len(closure[a[0]])):
            diff = [(i, u, step) for i, value in mon
                    for u, step in zip(private[i], (1, 1, value))]
            selected = {u for _, u, _ in diff}
            assert all(closure[s] <= closure[t] for t in supports if selected <= cells[t])
            y = 0
            for active in product((0, 1), repeat=len(diff)):
                x = start.copy()
                for flag, (i, _, step) in zip(active, diff):
                    x[i] = (x[i] + flag*step) % 3
                y ^= evaluate(x)
            assert all(closure[s] <= closure[t] for j, (t, _) in enumerate(columns)
                       if y >> j & 1)
            system.setdefault(closure[s], []).append(y)
        resolved = 0
        for k, tests in system.items():
            block = sum(1 << j for j, (s, _) in enumerate(columns) if closure[s] == k)
            assert all(y & ~(resolved | block) == 0 for y in tests)
            assert len(basis(y & block for y in tests)) == block.bit_count()
            resolved |= block
        assert resolved == (1 << 99) - 1
    print("C3 extraction", len(system), "closures, 8 full systems of 99 columns")


def rectangles():
    # Nonempty products of one-bit subsets. A free coordinate balances parity.
    checked = sound = 0
    for rect in product(((0,), (1,), (0, 1)), repeat=10):
        even = odd = 0
        for x in product(*rect):
            if sum(x) % 2:
                odd += 1
            else:
                even += 1
        assert (even == odd) == any(len(a) == 2 for a in rect)
        if not odd:
            assert even == 1
            sound += 1
        checked += 1
    assert (checked, sound) == (59049, 512)
    print("Parity rectangles", checked, "sound for even parity", sound)


def cube(n):
    # Bit j of each column holds that function's value at assignment j.
    full = (1 << (1 << n)) - 1
    bits = [(full // ((1 << (2 << j)) - 1)) * (((1 << (1 << j)) - 1) << (1 << j))
            for j in range(n)]
    return full, bits


def quad(v, mask):
    return len(basis(a & b & mask for i, a in enumerate(v) for b in v[:i+1]))


def gadget(x):
    a, b, c, p, q, r, v, w = x[:8]
    return (a & b & c) ^ (a & p) ^ (b & q) ^ (c & r) ^ (v & w)


def relabeling():
    full, x = cube(8)
    fibers = [(mask.bit_count(), quad([full] + x, mask))
              for mask in (full ^ gadget(x), gadget(x))]
    assert fibers == [(136, 37), (120, 37)]
    print("Fiber sizes and ranks", fibers)
    for d in range(1, 6):
        n = 2*d + 1
        full, x = cube(n)
        mask = sum(1 << j for j in range(1 << n) if j.bit_count() <= d)
        mon = [reduce(and_, sub, full) for k in range(d+1) for sub in combinations(x, k)]
        ranks = [len(basis(t & b for t in mon)) for b in (mask, full ^ mask)]
        assert ranks == [1 << (n-1)] * 2
        print("Majority", d, "ranks", ranks)

    full, x = cube(14)
    a, b, c = x[8:11]
    u, v, w = x[11:14]
    gates = [a & b, c & (a ^ b), u & v, x[0] & x[1]]
    g = gadget(x) ^ (a & b) ^ (b & c) ^ (a & c) ^ (u & v & w)
    assert g.bit_count() == 8192
    state = [full] + x
    ranks = []
    for gate in gates:
        state.append(gate)
        ranks.append((quad(state, full), quad(state, full ^ g)))
    assert ranks == [(118, 118), (129, 129), (143, 143), (158, 157)]
    # Equal ranks preclude loss. The exact final readout witnesses total loss.
    readout = reduce(xor, [gates[0], gates[1], gates[2] & w, gates[3] & x[2],
                           x[0] & x[3], x[1] & x[4], x[2] & x[5], x[6] & x[7]])
    assert readout == g
    print("Full and negative ranks", ranks)
    print("Cumulative losses", [0, 0, 0, readout.bit_count()])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    differences()
    extraction()
    rectangles()
    relabeling()
