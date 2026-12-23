"""Finite checks for Four choices and three replies. Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, log, log2
from random import Random


def two_trees():
    # The left output is a function of 0,1,2. The right output is a
    # function of the left output and an independent 0,1,2 state.
    states = ((1, 0), (2, 0), (0, 1), (0, 2))
    hist = Counter()
    for left in product(range(2), repeat=3):
        for right in product(range(2), repeat=6):
            observed = {(left[i], right[3*left[i]+j]) for i, j in states}
            hist[len(observed)] += 1
    assert max(hist) == 3 and sum(hist.values()) == 512
    print("Paired trees, report count -> tables", sorted(hist.items()))
    # If two distinct cells at the same pair were kept hidden, they
    # would no longer be separate queries. Public leaves are harmless.
    assert min((2 + 4*((n-2)//4)) / n for n in range(2, 5000)) == 0.4


def cut_audit():
    # A finite version of the cut count with smaller K. Source numbers
    # are negative. Each retained gate has a path to the output.
    rng = Random(7301)
    records = shared = cuts = 0
    for _ in range(600):
        count = rng.randint(8, 160)
        extra = rng.randrange(count)
        nodes = list(range(-count, 0))
        gates = []
        for i in range(count-1):
            if extra and rng.randrange(3) == 0:
                x, y = rng.choices(list(range(-count, len(gates))), k=2)
                nodes.append(len(gates))
                gates.append((x, y))
                extra -= 1
            x = nodes.pop(rng.randrange(len(nodes)))
            y = nodes.pop(rng.randrange(len(nodes)))
            nodes.append(len(gates))
            gates.append((x, y))
        while len(nodes) > 1:
            x, y = nodes.pop(), nodes.pop()
            nodes.append(len(gates))
            gates.append((x, y))
        uses = Counter(v for gate in gates for v in gate)
        uses[nodes[0]] += 1
        A = {v for v in uses if v >= 0 and uses[v] >= 2}
        B = {v for v in uses if v < 0 and uses[v] >= 2}
        assert len(A)+len(B) <= len(gates)-count+1
        K = rng.randint(2, 8)
        out, live = [], {}
        # Detach each subtree when it first attains K, including when
        # this optionally splits a tree of weight at most 2K.
        for i, gate in enumerate(gates):
            leaves = []
            for v in gate:
                if v < 0:
                    if v not in B:
                        leaves.append(v)
                else:
                    leaves.extend(live[v])
            assert len(leaves) <= 2*K
            if i in A or i == nodes[0] or len(leaves) >= K:
                out.append(leaves)
                leaves = []
            live[i] = leaves
        G = len(out) - len(A) - 1
        assert 0 <= G <= count//K
        assert sorted(v for tree in out for v in tree) == sorted(set(range(-count, 0))-B)
        eligible = [tree for tree in out if len(tree) >= 2]
        assert sum(map(len, eligible)) >= 2*count-len(gates)-2-G
        shared += len(A)
        cuts += G
        records += 1
    print("Wiring audits, shared roots, extra cuts", records, shared, cuts)


def signed_triples():
    # Bit masks on the 64 assignments of six variables exhaust every
    # possible overlap between two triples.
    clauses = []
    for pos in combinations(range(6), 3):
        for bad in product(range(2), repeat=3):
            mask = sum(1 << x for x in range(64)
                       if any((x >> i) & 1 != b for i, b in zip(pos, bad)))
            assert mask.bit_count() == 56
            clauses.append(mask)
    shared = [(a & b).bit_count() for a, b in combinations(clauses, 2)]
    assert max(shared) == 52 and len(shared) == 12720
    assert 14*(56-max(shared)) == 56
    print("Clause pairs, maximum joint passes out of 64", len(shared), max(shared))


def partitions(items):
    if not items:
        yield ()
        return
    x, *tail = items
    for part in partitions(tail):
        yield ((x,),) + part
        for i, block in enumerate(part):
            yield part[:i]+((x,)+block,)+part[i+1:]


PARTS = [p for p in partitions(list(range(4))) if len(p) <= 3]
FINE = [p for p in PARTS if len(p) == 3]


@lru_cache(maxsize=20000)
def optimum(T, fine):
    # T is a signed table on the 4-ary cube, zero outside uniqueness.
    # Replies may depend on the entire table and previous replies.
    if len(T) == 1:
        return abs(T[0])
    side = len(T)//4
    def merge(block):
        return tuple(sum(T[i*side+j] for i in block) for j in range(side))
    return max(sum(optimum(merge(block), fine) for block in p)
               for p in (FINE if fine else PARTS))


def adaptive():
    assert len(PARTS) == 14 and len(FINE) == 6
    assert min(sum(len(b) for b in p if len(b) >= 2) for p in PARTS) == 2
    rng = Random(203)
    checked = 0
    for dim, trials in [(1, 100), (2, 400), (3, 60)]:
        for _ in range(trials):
            T = tuple(rng.choice((-1, 0, 1)) for _ in range(4**dim))
            best = optimum(T, False)
            assert best == optimum(T, True)
            assert abs(sum(T)) <= best <= sum(map(abs, T))
            checked += 1
    # One question can preserve a binary label perfectly. More labels
    # from independent choices are essential.
    assert optimum((-1, 1, -1, 1), True) == 4
    # Four distinct rows, pairwise separated by a column.
    hard = tuple(1 if i == j else -1 for i in range(4) for j in range(4))
    assert optimum(hard, False) == 12
    print("Adaptive partitions, test tables, diagonal example score / 16",
          len(PARTS), checked, optimum(hard, True))


def moments():
    checks = 0
    for ell in range(1, 7):
        size = 1 << ell
        for a, b in combinations(range(size), 2):
            values = Counter((((a & x).bit_count() + bias) % 2,
                              ((b & x).bit_count()+bias) % 2)
                             for x in range(size) for bias in (0, 1))
            assert len(values) == 4 and set(values.values()) == {size//2}
            checks += 1
    for w in range(1000):
        assert int(w == 1) >= w-w*(w-1)
    assert log(32)+999*log(27/28) < 0
    assert log(4/3)/448000-log(15)/10**7 > 1/3000000
    h = -0.25*log2(0.25)-0.75*log2(0.75)
    assert 5.30 > 1/(1-h)
    assert 7/16*(1-7/16) == 63/256
    assert ceil(1/log2(8/7)) == 6
    print("Affine address pairs, entropy cutoff", checks, round(1/(1-h), 6))


def deletion():
    # Exact average number touched by uniform deletion, as in Section 9.
    checks = 0
    for M in range(1, 65):
        for t in range(1, M+1):
            for j in range(M+1):
                total = comb(M, j)
                touched = total-comb(M-t, j)
                assert touched*M <= t*j*total
                checks += 1
    print("Deletion inequalities", checks)


if __name__ == "__main__":
    two_trees()
    cut_audit()
    signed_triples()
    adaptive()
    moments()
    deletion()
    print("All finite checks passed.")
