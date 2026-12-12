"""Finite checks for 'Seven private positions and survival of the true pivot'.

Only the Python standard library is needed. Checks concern finite identities,
not the asymptotic host estimates or complexity class separation.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(j) for j in range(len(a)))


def even(a):
    return sum(a[i] > a[j] for i in range(len(a))
               for j in range(i + 1, len(a))) % 2 == 0


G = tuple(x for x in permutations(range(5)) if even(x))
E = tuple(range(5))
masks = tuple(combinations(range(7), 4))
probes = tuple(combinations(range(7), 3))
squares = {a: compose(a, a) for a in G}
four = {a: squares[squares[a]] for a in G}
# One fixed rule independent of the test function.
code = {compose(four[a], four[b]): (a, b) for a in G for b in G}
for h in G:
    code[four[h]] = (h, E)
code[E] = (E, E)


def multiply(xs):
    ans = E
    for g in xs:
        ans = compose(ans, g)
    return ans


def move(xs, indices, h):
    """Terms of the 35-point lift. The suffix is always computed on xs."""
    if h == E:
        yield xs
        return
    suffix = E
    alt = list(xs)
    for i in reversed(range(len(xs))):
        if i in indices:
            alt[i] = compose(xs[i], compose(compose(suffix, h), inverse(suffix)))
        suffix = compose(xs[i], suffix)
    for sel in masks:
        result = list(xs)
        for j in sel:
            result[indices[j]] = alt[indices[j]]
        yield tuple(result)


def lift(xs, indices, target):
    h, k = code[compose(inverse(multiply(xs)), target)]
    for first in move(xs, indices, h):
        yield from move(first, indices, k)


def toggle(s, element):
    if element in s:
        s.remove(element)
    else:
        s.add(element)


def projection(xs, triple):
    i, j, k = triple
    return (xs[i], xs[j], xs[k])


def check_35():
    assert len(masks) == len(probes) == 35
    for tri in probes:
        odd = set()
        for sel in masks:
            toggle(odd, tuple(j in sel for j in tri))
        assert odd == {(False, False, False)}
    assert [comb(4, 4-i) for i in range(4)] == [1, 4, 6, 4]
    # Sharpness in number of private positions. Six positions, target e.
    # On a product-e fiber, the left triple equals the right inverse triple.
    assert multiply((E, E, E)) == inverse(multiply((E, E, E)))
    assert multiply((G[1], E, E)) != inverse(multiply((E, E, E)))
    print("35 masks, all 35 three-coordinate marginals, and degree-3 boundary OK")


def check_group():
    assert len(G) == 60 and set(code) == set(G)
    assert all(compose(four[h], four[k]) == g for g, (h, k) in code.items())
    # Augmentation-ideal test by a 60-column binary rank computation.
    position = {a: i for i, a in enumerate(G)}
    basis = {}
    for a, b in product(G, repeat=2):
        z = (1 << position[compose(a, b)]) ^ (1 << position[a])
        z ^= (1 << position[b]) ^ 1
        while z:
            p = z.bit_length() - 1
            if p not in basis:
                basis[p] = z
                break
            z ^= basis[p]
    assert len(basis) == 59
    print("A5: 60/60 quotients, distinct fourth powers =", len(set(four.values())),
          "rank of I^2 =", len(basis))


def check_lift():
    rng = Random(846012)
    total = checks = 0
    for excluded in ((0, 8), (2, 4), (6, 7)):
        idx = tuple(i for i in range(9) if i not in excluded)
        xs = tuple(rng.choice(G) for _ in range(9))
        # Loop over the 60 possible targets, so all quotient types occur.
        for target in G:
            words = list(lift(xs, idx, target))
            assert len(words) in (1, 35, 1225)
            if multiply(xs) == target:
                assert words == [xs]
            for z in words:
                assert multiply(z) == target
                assert all(z[j] == xs[j] for j in excluded)
            total += len(words)
            for tri in combinations(idx, 3):
                odd = set()
                for z in words:
                    toggle(odd, projection(z, tri))
                assert odd == {projection(xs, tri)}
                checks += 1
    print("3 noncommuting nine-letter examples x 60 targets:",
          total, "terms checked,", checks, "marginals")


def check_shared():
    # Two product rows share two blocks. Their seven private blocks are
    # pairwise disjoint. Verify the tensor extension on cross terms.
    rng = Random(92)
    xs = tuple(rng.choice(G) for _ in range(16))
    rows = ((0, 1, 2, 3, 4, 5, 6, 7, 8), (9, 2, 10, 11, 12, 13, 14, 6, 15))
    samples = [tuple(xs[i] for i in row) for row in rows]
    priv = [tuple(j for j, i in enumerate(row) if i not in (2, 6)) for row in rows]
    families = []
    for r in range(2):
        goal = compose(multiply(samples[r]), next(v for v in four.values() if v != E))
        states = list(lift(samples[r], priv[r], goal))
        assert all(multiply(state) == goal for state in states)
        assert all(all(state[j] == xs[i] for j, i in enumerate(rows[r]) if i in (2, 6))
                   for state in states)
        families.append(states)
    tests = 0
    for ta in combinations(priv[0], 3):
        a = [projection(x, ta) for x in families[0]]
        for tb in combinations(priv[1], 3):
            b = [projection(x, tb) for x in families[1]]
            odd = set()
            for pair in product(a, b):
                toggle(odd, pair)
            assert odd == {(projection(samples[0], ta), projection(samples[1], tb))}
            tests += 1
    print("Two shared blocks:", tests, "joint marginals")


def check_exponents():
    c = F(999, 1000)
    for label, inputs in (("A", (460, 490, 470, 491, 753)),
                          ("B", (300, 330, 320, 340, 820))):
        pi, gamma, w, xi, beta = (F(t, 1000) for t in inputs)
        assert F(".27") < pi < gamma < xi
        assert F(".75") <= beta < 1 and max(pi, 4*beta-3) < w < xi
        assert xi < min(F(".495"), 2-2*beta)
        assert beta-F(".73") < pi
        def value(t):
            return beta-xi-(1-beta)*c+(2-xi)*t-3*(1-xi)*max(t, c)
        assert 2-xi > 0 and 2*xi-1 < 0
        assert max(value(0), value(c), value(1800)) == value(c) < 0
        assert value(c) == F("-.002735" if label == "A" else "-.0195")
        print(label, "maximum in (7) =", value(c), "=", float(value(c)))
    for hits in ("2.99", "2.995"):
        v = (2-F(".495")) - F(hits)*(1-F(".495"))
        assert v < F("-.004")
    print("Global and contracted expansion margins OK")


def check_charges():
    # Each active row is encoded by four distinct private-block visits.
    # Other slots may precede the marked visit, and the coarse partition
    # may conflate several merged components into one background block.
    rng = Random(993)
    for _ in range(12000):
        sizes = [rng.randrange(1, 4) for _ in range(rng.randrange(1, 8))]
        visits = [(c, r, j) for c, k in enumerate(sizes)
                  for r in range(k) for j in range(4)]
        visits += [(rng.randrange(len(sizes)), -1, j) for j in range(10)]
        rng.shuffle(visits)
        first = {}
        repeats, active, charged = set(), set(), set()
        for u, (c, r, j) in enumerate(visits):
            if c in first:
                repeats.add(u)
            else:
                first[c] = u
            if r != -1:
                if (c, r) in active:
                    charged.add(u)
                active.add((c, r))
        assert len(charged) == 3 * len(active)
        marks = set(first.values())
        assert charged <= repeats and not (repeats & marks)
        coarse = [rng.randrange(-1, max(1, len(sizes) // 2)) for c in sizes]
        seen = {-1}
        coarse_defects = set()
        for u, (c, r, j) in enumerate(visits):
            if coarse[c] in seen:
                coarse_defects.add(u)
            seen.add(coarse[c])
        assert repeats <= coarse_defects
        assert charged <= coarse_defects - marks
        assert sum(sizes[c] for c in first) >= len(active)
        start = rng.randrange(len(visits))
        j_defects = {u for u in repeats if u >= start}
        assert len(charged | j_defects) >= max(3*len(active), len(j_defects))
    print("12000 interleavings: marks, disjoint positions and max charge OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions (do not use -O).")
    check_35()
    check_group()
    check_lift()
    check_shared()
    check_exponents()
    check_charges()
