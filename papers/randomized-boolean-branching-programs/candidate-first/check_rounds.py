"""Finite checks for rounds.tex. Use Python 3.10+ with assertions enabled.

The graph and codes have deliberately small sizes. These checks cover local
steps of the argument, not the limiting constants or the property (T) input.
"""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from check_rank import dot, ev, ker, on, rank, span
from check_slots import field


def graph():
    """Check edge labels and their inverse description on nonzero GF(4) triples."""
    F = field(4, 7)
    gen = [(i, j, a) for i in range(3) for j in range(3)
           if i != j for a in (1, 2)] + [(0, 0, 0)] * 12

    def step(v, index):
        i, j, a = gen[index]
        return v ^ (F[a][(v >> (2*j)) & 3] << (2*i))

    first = range(1, 64)
    assert all(step(step(v, g), g) == v for v in first for g in range(24))
    seen = {1}
    while True:
        expanded = {step(v, g) for v in seen for g in range(24)}
        if expanded == seen:
            break
        seen = expanded
    assert len(seen) == 63
    incoming = {v: [] for v in first}
    for v, a, b in product(first, range(24), range(24)):
        dest = step(step(v, a), b)
        incoming[dest].append(v | (a << 6) | (b << 11))
    for v, labels in incoming.items():
        inverse = {step(step(v, b), a) | (a << 6) | (b << 11)
                   for a, b in product(range(24), repeat=2)}
        assert len(labels) == len(inverse) == 24**2
        assert set(labels) == inverse
        assert rank(labels) <= 9*3 + 10

    # A larger extension shows a strict bound on the incident span.
    large = field(256, 0x11B)
    source = Random(103)
    for _ in range(32):
        v = source.randrange(1, 1 << 24)
        labels = []
        for g, (i, j, a) in enumerate(gen):
            u = v ^ (large[a][(v >> (8*j)) & 255] << (8*i))
            labels.append(u | (g << 24))
        assert rank(labels) <= 9*2 + 5 < 29
    print(f"The graph checks passed for {63*24**2} labelled edges and 32 further spans.")


def restrictions():
    """Take a single local parity check on the 16 points of GF(16)."""
    M = field(16, 0x13)
    # Binary monomials up to degree two, including the constant.
    rows = [sum(1 << x for x in range(16) if x & mask == mask)
            for mask in range(16) if mask.bit_count() <= 2]
    A = span(ker(rows, 16))
    assert len(A) == 32
    # The low output bit of every cubic gives a mask or its complement.
    masks = set()
    four = Counter()
    for c0, c1, c2, c3 in product(range(16), repeat=4):
        word = [c0 ^ M[x][c1 ^ M[x][c2 ^ M[x][c3]]] for x in range(16)]
        masks.add(sum((y & 1) << i for i, y in enumerate(word)))
        four[tuple(word[i] for i in (0, 3, 5, 14))] += 1
    assert len(four) == 16**4 and max(four.values()) == 1
    for m in masks:
        assert m ^ 65535 in masks
        assert all(dot(v, m) == 0 for v in A)
    print(f"All {16**4} cubics interpolate on four points. "
          f"{len(masks)} masks preserve the parity check on {len(A)} codewords.")


def chunks():
    """Test local checks, erasures and the codimension estimate on eight chunks."""
    # Inner words are (b, a+b, a, b). Two component strings must each
    # have even parity separately on the first and last four chunks.
    n = 32
    G = (2, 3, 1, 2)
    inner = [ev(G, x) for x in range(4)]
    outer = ((1 << 4)-1, 15 << 4)
    coeffs = ker(outer, 8)
    base = [sum(inner[((z >> j) & 1) << i] << (4*j) for j in range(8))
            for z in coeffs for i in (0, 1)]
    assert rank(base) == 12
    Y = tuple(1 << (4*i+2) for i in range(8))
    # Restricting to either block preserves membership in the auxiliary
    # even-weight code on all eight chunks.
    for block in (range(4), range(4, 8)):
        for v in base:
            assert ev(Y, v).bit_count() % 2 == 0
            assert sum(v >> (4*j) & 1 for j in block) % 2 == 0
            assert sum(v >> (4*j+2) & 1 for j in block) % 2 == 0

    rng = Random(94)
    cases = 0
    nonzero = 0
    for _ in range(512):
        S, J, failed = [], [], 0
        miss = rng.randrange(8)
        for e in range(8):
            i = rng.randrange(4)
            if rng.randrange(2):
                S.append(1 << (4*e+i))
                failed += not (G[i] & 2)
            pair = rng.choice([(x, y) for x, y in combinations(range(4), 2)
                               if G[x] != G[y] and i in (x, y)])
            J.extend(1 << (4*e+j) for j in ((i,) if e == miss else pair))
        assert set(S) <= set(J)
        # One rank loss at most. A nonzero component has weight at least two.
        for block in (range(4), range(4, 8)):
            aux = [sum(inner[(u >> j & 1) << i] << (4*pos)
                       for j, pos in enumerate(block))
                   for u in (3, 5, 9) for i in (0, 1)]
            assert on(J, aux) == len(aux)
        assert on(J, base) == len(base)
        H = [rng.getrandbits(n)]
        cond = [sum(dot(b, row) << j for j, b in enumerate(base)) for row in S+H]
        allowed = ker(cond, len(base))
        space = []
        for z in allowed:
            word = 0
            for i, b in enumerate(base):
                if z >> i & 1:
                    word ^= b
            assert not ev(S+H, word)
            space.append(word)
        loss = len(Y) - on(Y, space)
        assert loss <= failed + 2*len(outer) + len(H)
        nonzero += loss > 0
        cases += 1
    assert nonzero
    print(f"All {cases} pairs of read sets passed the local rank and codimension tests.")


def affine():
    """Directly average the shifted projection over random affine constraints."""
    M = field(16, 0x13)
    inv = [0] + [M[i].index(1) for i in range(1, 16)]

    def trace(x):
        result = 0
        for _ in range(4):
            result ^= x
            x = M[x][x]
        return result

    theta = next(x for x in range(16) if trace(x))
    rng = Random(94)
    total = 0
    for entries, codim in product((1, 2), range(3)):
        for _ in range(64):
            rows = rng.sample(range(1, 256), codim)
            assert rank(rows) == codim
            rhs = rng.randrange(1 << codim)
            tags = rng.sample(range(1, 16), entries)
            masks = [rng.randint(1, 15) for _ in tags]
            shifts = [rng.randrange(256) for _ in tags]
            signs = []
            for x in range(256):
                out = 0
                for z, c, g in zip(tags, shifts, masks):
                    u, v = (x ^ c) & 15, (x ^ c) >> 4
                    f = M[u][u] ^ M[z][u] ^ M[theta][M[z][z]]
                    assert f
                    out ^= M[g][M[v][inv[f]]]
                signs.append((-1)**trace(out))
            direct = sum(t for x, t in enumerate(signs) if ev(rows, x) == rhs)
            expansion = 0
            for s in range(1 << codim):
                term = sum(t * (-1)**dot(s, ev(rows, x) ^ rhs)
                           for x, t in enumerate(signs))
                assert abs(term) <= 16*2*entries
                expansion += term
            assert expansion == direct << codim
            total += 1
    print(f"The affine character expansion matched {total} direct conditional sums.")


def schedules():
    """Check disjoint intervals on all small paths, allowing empty rounds."""
    n = 54
    scales = ((54, 43), (42, 31), (30, 20), (19, 10), (9, 3))
    total = 0
    for q in range(1, 5):
        for cuts in combinations(range(n+q-1), q-1):
            # Bars after stars. The differences of cuts can be zero.
            path = [n] + [n-(p-i) for i, p in enumerate(cuts)] + [0]
            failed = 0
            for upper, lower in scales:
                i = next(i for i in range(1, q+1) if path[i] <= lower)
                ok = any(a >= upper and b <= lower for a, b in zip(path, path[1:]))
                assert ok == (path[i-1] >= upper)
                if not ok:
                    assert lower < path[i-1] < upper
                    failed += 1
            assert failed <= q-1
            total += 1
    assert total == sum(comb(n+q-1, q-1) for q in range(1, 5))
    # A unit-step schedule need not skip even one interval.
    assert not any(a-b == 1 for a, b in scales)
    print(f"All {total} schedules with at most four rounds passed the scale count.")


def late_choices():
    """Compare leaf deficits with per-arrangement unions after one early read."""
    n, d, labels = 6, 3, 4
    rng = Random(100)
    output = [rng.randrange(2) for _ in range(1 << n)]
    pilot = [ev((0b011101, 0b110011), x) for x in range(1 << n)]
    addresses = [1 << i for i in range(n)]
    all_sets = [sum(t) for t in combinations(addresses, d)]
    # The discarded label depends on the final set, before its answers.
    discard = {j: rng.randrange(labels) for j in all_sets}
    table = Counter((j, x & j, output[x], pilot[x])
                    for j in all_sets for x in range(1 << n))
    tests = changes = strict = 0
    for root in addresses:
        available = [b for b in addresses if b != root]
        plans = [(a, b, c) for a, b, c in product(available, repeat=3)
                 if b != a and c != a]
        for early in (0, root):
            ideal = [x for x in range(1 << n) if x & root == early]
            for a, b, c in plans:
                sets = {root | a | b, root | a | c}
                changes += len({discard[j] for j in sets}) > 1
                for target in (0, 1):
                    # Sum positive leaf deficits, maximizing over leaf labels.
                    actual, bound = 0, len(ideal)
                    for x in ideal:
                        j = root | a | (c if x & a else b)
                        total = sum(table[j, x & j, target, i] for i in range(labels))
                        actual += max(0, labels-total)
                        # For each label union over its own passing sets.
                        for i in range(labels):
                            bound += any(discard[f] != i and
                                         not table[f, x & f, target, i] for f in sets)
                    assert actual <= bound
                    strict += bound < labels*len(ideal)
                    tests += 1
    assert min(strict, changes) > 0
    print(f"All {tests} conditional tests passed with {changes} changes of discarded label.")

    # A query in each pair selects the next side by its reply.
    cuts = 0
    for depth in range(2, 12):
        for s in range(1, depth):
            hist = Counter()
            for word in range(1 << depth):
                prefix = word & ((1 << s)-1)
                final = sum(1 << (2*i+((word << 1) >> i & 1)) for i in range(depth))
                hist[prefix, final] += 1
            assert set(hist.values()) == {2}
            assert len(hist) == (1 << s) * (1 << (depth-s-1))
            cuts += 1
    print(f"The pair example has the claimed conditional entropy at all {cuts} cuts.")


def budgets():
    """Check logarithmic upper bounds without materializing a degree 24**w graph."""
    for z in (64, 80, 128, 192, 256):
        w = 1 << z
        # The walk contracts below 2**(-z**3-1) and the monomial expansion
        # times the local check fraction is at most w**(-120), with slack.
        assert w > (z**3 + 1) << 26
        degree = 32*z
        bound = (z+6-(degree.bit_length()-1))*degree
        assert bound + 120*z + 8 < z**3//2
        assert z**3 + 2 < 4*w
        # The number of possible read sets after the announcement.
        assert (80*z+2) < 1 << (16*z)
    print("All five logarithmic budget examples passed.")


if __name__ == "__main__":
    graph()
    restrictions()
    chunks()
    affine()
    schedules()
    late_choices()
    budgets()
