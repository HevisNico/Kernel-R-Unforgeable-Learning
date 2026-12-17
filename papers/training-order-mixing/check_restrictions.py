"""Finite checks for Sampling separated distributions. Python 3.10+."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


M = 5
N = 6
STAR = -1
CUBE = list(product((0, 1), repeat=M))
RESTRICTIONS = list(product((STAR, 0, 1), repeat=M))
# A signed literal +/-j means seed bit j-1 is one/zero.
DNFS = (
    ((1, 2), (-2, 3), (4, -5)),
    ((-3, 5), (1, -4), (2, 4)),
    ((-4, -5), (3, 1), (-2,)),
    ((-1, 2), (3, -4), (-3, -5)),
    ((4, 5), (-4, -1), (2, 3)),
    ((2, -3), (1, 5), (-5, -4)),
)


def matches(x, rho):
    return all(r == STAR or r == b for b, r in zip(x, rho))


def assign(x, ids, values):
    out = list(x)
    for i, b in zip(ids, values, strict=True):
        out[i] = b
    return tuple(out)


def literals(term):
    return [(abs(v)-1, int(v > 0)) for v in term]


def first(rho, f, satisfied):
    for term in DNFS[f]:
        if all(rho[i] == b or (rho[i] == STAR and not satisfied)
               for i, b in literals(term)):
            return term
    return None


def tree_path(x, j):
    i = j % M
    path = [i]
    while len(path) < 3 and x[i] != STAR:
        i = (i + 1 + x[i]) % M
        path.append(i)
    return path


def evaluate(mode, x):
    if mode == "tree":
        return tuple(sum(x[i] for i in tree_path(x, j)) % 2 for j in range(N))
    return tuple(int(first(x, j, True) is not None) for j in range(N))


@lru_cache(None)
def live(mode, rho):
    vectors = [evaluate(mode, x) for x in CUBE if matches(x, rho)]
    return [j for j, values in enumerate(zip(*vectors)) if len(set(values)) > 1]


@lru_cache(None)
def optimum(mode, rho):
    if len(live(mode, rho)) <= 1:
        return 0
    return 1 + min(max(optimum(mode, assign(rho, [i], [b])) for b in (0, 1))
                   for i, r in enumerate(rho) if r == STAR)


def exercise(mode, rho, indices):
    """Choose one witness per successful restriction and index list."""
    state = encoded = rho
    record = []
    used = 0
    for j in indices:
        if j not in live(mode, state):
            return False
        if mode == "tree":
            path = tree_path(state, j)
            assert state[path[-1]] == STAR
            ids = [path[-1]]
            record.append(len(path))
        else:
            term = first(state, j, False)
            lit = literals(term)
            positions = [h for h, (i, _) in enumerate(lit) if state[i] == STAR]
            ids = [lit[h][0] for h in positions]
            assert ids
        values = max(product((0, 1), repeat=len(ids)),
                     key=lambda v: optimum(mode, assign(state, ids, v)))
        new = assign(state, ids, values)
        assert optimum(mode, new) >= optimum(mode, state)-len(ids)
        if mode == "tree":
            encoded = assign(encoded, ids, values)
        else:
            encoded = assign(encoded, ids, [lit[h][1] for h in positions])
            record.append((positions, values))
        state = new
        used += len(ids)
        if used >= len(indices):
            break
    altered = []
    for j, rec in zip(indices, record):
        if mode == "tree":
            altered.append(tree_path(encoded, j)[rec-1])
        else:
            positions, values = rec
            lit = literals(first(encoded, j, True))
            ids = [lit[h][0] for h in positions]
            encoded = assign(encoded, ids, values)
            altered.extend(ids)
    assert len(set(altered)) == used
    assert assign(encoded, altered, [STAR]*used) == rho
    return True


def test_encoding(mode):
    count = bad = 0
    for rho in RESTRICTIONS:
        successes = sum(exercise(mode, rho, seq) for seq in product(range(N), repeat=2))
        if optimum(mode, rho) > 2:
            bad += 1
            assert successes >= 4  # At least two eligible outputs per stage.
        count += successes
    assert bad > 0
    print(f"{mode}: {len(RESTRICTIONS)} restrictions, {count} decoded witnesses, "
          f"{bad} with minimum common depth > 2")


def batches(state, f, steps=()):
    """Virtual canonical prefixes through the first batch of > 2 queries."""
    if sum(len(r[0]) for r in steps) > 2:
        yield steps
        return
    term = first(state, f, False)
    if term is None:
        return
    lit = literals(term)
    pos = [k for k, (i, _) in enumerate(lit) if state[i] == STAR]
    if not pos:
        return
    ids = [lit[h][0] for h in pos]
    targets = [lit[h][1] for h in pos]
    for v in product((0, 1), repeat=len(pos)):
        yield from batches(assign(state, ids, v), f, steps + ((pos, v, ids, targets),))


def test_batches():
    checks = distinct = 0
    for rho, f in product(RESTRICTIONS, range(N)):
        for steps in batches(rho, f):
            flat = tuple(i for _, _, ids, _ in steps for i in ids)
            target = tuple(b for _, _, _, values in steps for b in values)
            encoded = assign(rho, flat, target)
            virtual = tuple(b for _, bits, _, _ in steps for b in bits)
            for actual in product((0, 1), repeat=len(flat)):
                altered = []
                state = encoded
                for pos, v, _, _ in steps:
                    term = literals(first(state, f, True))
                    ids = [term[h][0] for h in pos]
                    state = assign(state, ids, v)
                    altered.extend(ids)
                state = assign(state, altered, actual)
                assert state == assign(rho, flat, actual)
                assert assign(state, altered, [STAR]*len(flat)) == rho
                checks += 1
                distinct += virtual != actual
    assert distinct
    print(f"batches: {checks} decodings, {distinct} with different virtual and actual answers")


def test_labels():
    # The eight linear functions on the seven nonzero binary triples.
    words = [tuple((a & b).bit_count() % 2 for b in range(1, 8)) for a in range(8)]
    assert min(sum(x != y for x, y in zip(v, w)) for v, w in combinations(words, 2)) == 4
    projections = 0
    for mask in range(1 << 7):
        if mask.bit_count() > 3:
            continue
        assert len({tuple(v for j, v in enumerate(w) if not (mask >> j & 1))
                    for w in words}) == 8
        projections += 1
    print(f"labels: all {projections} masks leaving at most three unknown outputs")


def select(keys, rank):
    active = list(range(len(keys)))
    denominator = 1
    while len(active) > 1:
        denominator *= 2
        approx = {v: int(keys[v] * denominator) for v in active}
        pivot = sorted(approx.values())[rank]
        rank -= sum(v < pivot-2 for v in approx.values())
        active = [v for v in active if abs(approx[v]-pivot) <= 2]
        assert denominator <= 2**20
    return active[0]


def test_selection():
    keys = [Fraction(x, 100000) for x in (3, 5, 6, 100, 50001, 99999)]
    for order in permutations(keys):
        expected = sorted(range(len(order)), key=order.__getitem__)
        assert [select(order, i) for i in range(len(order))] == expected
    print(f"selection: {factorial(len(keys))} orders, every rank recovered")


if __name__ == "__main__":
    test_encoding("tree")
    test_encoding("DNF")
    test_batches()
    test_labels()
    test_selection()
