"""Finite checks for survival under repeated restrictions. Python 3.10+."""

from itertools import combinations, product
from math import comb

from grid import check_grid


def rank_mod_three(rows):
    """Ordinary elimination for the small intersection matrices."""
    pivots = {}
    for row in rows:
        for i, pivot in pivots.items():
            if row[i]:
                row = [(x - row[i] * y) % 3 for x, y in zip(row, pivot)]
        if any(row):
            i = next(i for i, x in enumerate(row) if x)
            pivots[i] = [(row[i] * x) % 3 for x in row]
    return len(pivots)


def intersection_rank(family):
    return rank_mod_three([int(bool(a & b)) for b in family] for a in family)


def partitions(n):
    """One coloring per permutation orbit, including unused colors."""
    def extend(prefix):
        if len(prefix) == n:
            yield prefix
            return
        for c in range(min(3, max(prefix) + 2)):
            yield from extend(prefix + (c,))

    yield from extend((0,))


def graph_check(n):
    pairs = list(combinations(range(n), 2))
    words = list(partitions(n))
    edge_bit = {e: 1 << i for i, e in enumerate(pairs)}
    survives = {edge_bit[u, v]: sum(1 << j for j, w in enumerate(words) if w[u] != w[v])
                for u, v in pairs}
    maximal = sum(1 << j for j, w in enumerate(words) if max(w) == 2)
    assert maximal.bit_count() == (3**n - 3*2**n + 3) // 6

    full = [(1 << len(words)) - 1]
    for g in range(1, 1 << len(pairs)):
        bit = g & -g
        full.append(full[g ^ bit] & survives[bit])
    assert all(bool(state) == bool(state & maximal) for state in full)
    assert len(set(full)) == len({state & maximal for state in full})

    # For each missing pair, try every choice of the two helper vertices.
    diamonds = []
    for u, v in pairs:
        probes = []
        for a, b in combinations(set(range(n)) - {u, v}, 2):
            clique = sum(edge_bit[e] for e in combinations(sorted((u, v, a, b)), 2))
            probes.append(clique ^ edge_bit[u, v])
        diamonds.append(probes)

    # Reconstruct the full set of colorings using only yes/no probes.
    for g, state in enumerate(full):
        recovered = full[0]
        for i, probes in enumerate(diamonds):
            if not any(full[g | t] for t in probes):
                recovered &= survives[1 << i]
        assert recovered == state
        if g.bit_count() <= 4:
            assert bool(full[g]) == bool(full[g | 1])
    assert full[0] != full[1]

    # Superset inversion of the function g -> 1[g is colorable].
    coeff = [int(bool(s)) for s in full]
    for bit in edge_bit.values():
        for g in range(len(full)):
            if not (g & bit):
                coeff[g] = (coeff[g] - coeff[g | bit]) % 3
    exact = sum(x != 0 for x in coeff)
    if n == 4:
        assert intersection_rank(sorted(set(full))) == exact
        ac, ad, bc, bd = (edge_bit[e] for e in [(0, 2), (0, 3), (1, 2), (1, 3)])
        ab, cd = edge_bit[0, 1], edge_bit[2, 3]
        path = ac | bc | bd
        cycle = path | ad
        assert full[path | ab] and full[cycle | ab]
        assert full[path | ab | cd] and not full[cycle | ab | cd]
    print(f"graphs n={n}: inputs={len(full)}, families={len(set(full))}, "
          f"whole-vector={maximal.bit_count()}, exact-bit={exact}")


def odd_cycle_check():
    """Private cycle colors must avoid the corresponding data colors."""
    for m in (3, 5, 7):
        cycles = [w for w in product(range(3), repeat=m)
                  if all(w[i] != w[i-1] for i in range(m))]
        for word in product((0, 1), repeat=m):
            ok = any(all(a != b for a, b in zip(word, w)) for w in cycles)
            assert ok == (len(set(word)) == 2)

    # With the anchor triangle fixed, record every possible set of pairs
    # sharing the third color on the two data sides of the m=3 block.
    payloads = [sum(1 << (3*i + j) for i in range(3) for j in range(3)
                    if a >> i & 1 and b >> j & 1)
                for a, b in product(range(1, 7), repeat=2)]
    states = [sum(1 << i for i, mask in enumerate(payloads) if not (mask & ~allowed))
              for allowed in range(512)]
    for x, left in enumerate(states):
        assert all(bool(left & right) == bool(x & y) for y, right in enumerate(states))
    print("odd cycles: lengths 3, 5, 7, tested 262144 pairs of graph histories")


def submasks(state):
    """Nonempty proper submasks only."""
    part = (state - 1) & state
    while part:
        yield part
        part = (part - 1) & state


def formula_check(n):
    """Exhaust closed witness families for clauses of width at most three."""
    words = list(product((0, 1), repeat=n))
    all_words = (1 << len(words)) - 1
    # A clause forbids one pattern on its coordinates. Shorter clauses can
    # be obtained by forbidding every extension of the shorter pattern.
    forbidden = []
    for scope in combinations(range(n), min(3, n)):
        for pat in product((0, 1), repeat=len(scope)):
            forbidden.append(sum(1 << i for i, w in enumerate(words)
                                 if tuple(w[j] for j in scope) == pat))
    size = {}
    for sample in range(all_words + 1):
        closure = all_words
        for pattern in forbidden:
            if not (sample & pattern):
                closure &= ~pattern
        size[closure] = min(size.get(closure, len(words)), sample.bit_count())

    # Restrict the monomials to the closed sets and invert the containment matrix.
    coefficient = {0: 0}
    for state in sorted(size):
        if state:
            subtotal = sum(coefficient.get(part, 0) for part in submasks(state))
            coefficient[state] = (1 - subtotal) % 3
    exact = sum(c != 0 for c in coefficient.values())
    degree = max(size[t] for t, c in coefficient.items() if c)
    assert degree <= sum(comb(n, j) for j in range(4))
    if n <= 3:
        assert intersection_rank(sorted(size)) == exact == (1 << (1 << n)) - 1
        assert degree == 1 << n
    if n == 4:
        assert cube_audit() == (len(size), exact, degree)
    print(f"width three n={n}: families={len(size)}, whole-vector={1 << n}, "
          f"exact-bit={exact}, degree={degree}")


def cube_audit():
    """Independent n=4 check. Each three-literal clause forbids a cube edge."""
    edges = [(i, i ^ (1 << j)) for i in range(16) for j in range(4)
             if not (i >> j & 1)]
    # Inclusion-exclusion over surviving words. A set survives exactly when
    # none of its incident edges has been forbidden.
    coefficient, size = {}, {}
    for words in range(1, 1 << 16):
        incident = sum(1 << j for j, (u, v) in enumerate(edges)
                       if words >> u & 1 or words >> v & 1)
        sign = 1 if words.bit_count() % 2 else -1
        coefficient[incident] = coefficient.get(incident, 0) + sign
        size[incident] = min(size.get(incident, 16), words.bit_count())
    active = [key for key, value in coefficient.items() if value % 3]
    return len(size) + 1, len(active), max(size[key] for key in active)


def check_contexts():
    sets, words = check_grid(3)
    all_words = (1 << len(words)) - 1
    masks = [all_words ^ (sets[a] & sets[b] & sets[c]) for a, b, c in words]
    # Keep eight available witnesses, try every pair of restrictions.
    start = all_words
    for blocker in masks[8:]:
        start &= blocker
    states = []
    for subset in range(256):
        state = start
        for i in range(8):
            if not (subset >> i & 1):
                state &= masks[i]
        assert state == subset
        states.append(state)
    assert intersection_rank(states) == 255
    print("grid slice: 256 states, 65536 pairs of restrictions, exact-bit=255")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that checks execute.")
    for order in range(4, 7):
        graph_check(order)
    odd_cycle_check()
    for order in range(1, 5):
        formula_check(order)
    check_contexts()
    for side in (4, 5, 6):
        check_grid(side)
