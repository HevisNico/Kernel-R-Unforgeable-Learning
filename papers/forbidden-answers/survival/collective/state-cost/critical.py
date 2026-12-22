"""Finite checks for 'How many reset values can one message hide?'

Run python3 -B critical.py with assertions enabled, Python 3.10 or later.
All vector and subset coordinates are binary. A point v has bit 1 << v.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random


def linear(cols, v):
    result = 0
    for i, x in enumerate(cols):
        if (v >> i) & 1:
            result ^= x
    return result


def points(s):
    while s:
        low = s & -s
        yield low.bit_length()-1
        s ^= low


def subsets(whole):
    s = whole
    while True:
        yield s
        if not s:
            return
        s = (s-1) & whole


def mask(values):
    out = 0
    for x in values:
        out |= 1 << x
    return out


@lru_cache(None)
def flats(b):
    layers = [{1}]
    for _ in range(b):
        layer = set()
        for span in layers[-1]:
            for x in range(1, 1 << b):
                if not span >> x & 1:
                    layer.add(span | mask(v ^ x for v in points(span)))
        layers.append(layer)
    return tuple((b-d, f) for d in range(b, -1, -1) for f in layers[d])


@lru_cache(None)
def chi(b, s):
    assert not (s & 1) and s.bit_length() <= 1 << b
    return next(c for c, flat in flats(b) if not s & flat)


def geometry():
    assert len(flats(4)) == 67
    minima = [16]*5
    for s in range(0, 1 << 16, 2):
        c = chi(4, s)
        minima[c] = min(minima[c], s.bit_count())
        assert (1 << c)-1 <= s.bit_count()
    assert minima == [0, 1, 3, 7, 15]
    cases = 0
    for cols in product(range(8), repeat=3):
        images = [linear(cols, v) for v in range(8)]
        for s in range(0, 256, 2):
            image = mask(images[v] for v in points(s))
            if not (image & 1):
                assert chi(3, s) <= chi(3, image)
                cases += 1
    for a, b in product(range(0, 256, 2), repeat=2):
        assert chi(3, a | b) <= chi(3, a)+chi(3, b)
    assert min(max(chi(3, s), chi(3, 254 ^ s)) for s in range(0, 256, 2)) == 2
    # Cover all nonzero versions with i colors at dimension i*ell.
    for i, ell in ((2, 1), (2, 2), (3, 1), (4, 1)):
        groups = [0]*i
        for v in range(1, 1 << (i*ell)):
            groups[((v & -v).bit_length()-1)//ell] |= 1 << v
        assert all(chi(i*ell, s) <= ell for s in groups)
    print(f"Critical numbers: 32768 sets, minimum sizes {minima},"
          f" {cases} nonzero images, 16384 unions")


def col_basis(words, t):
    """Echelon basis of the columns, each a short vector over the cells."""
    basis = [0]*len(words)
    for j in range(t):
        col = sum(((word >> j) & 1) << i for i, word in enumerate(words))
        while col:
            i = (col & -col).bit_length()-1
            if basis[i]:
                col ^= basis[i]
            else:
                basis[i] = col
                break
    return [v for v in basis if v]


def dependencies(cells, t):
    """Test whether all selected (version, orientation) cells fit a map."""
    versions, words = zip(*cells)
    basis = col_basis(words, t)
    for s in range(1 << len(cells)):
        if not linear(versions, s) and any((v & s).bit_count() & 1 for v in basis):
            return False
    return True


def maps():
    rng = Random(839)
    grid = list(product(range(1, 8), range(4)))
    candidates = [tuple(linear(cols, v) for v in range(8))
                  for cols in product(range(4), repeat=3)]
    passed = tests = 0
    for size in range(1, 9):
        for _ in range(512):
            trial = rng.sample(grid, size)
            ok = any(all(m[v] == x for v, x in trial) for m in candidates)
            assert dependencies(trial, 2) == ok
            passed += ok
            # A linear injection into 257 bits preserves all dependencies.
            long = [1 | rng.getrandbits(255) << 2, 2 | rng.getrandbits(255) << 2]
            lifted = [(v, linear(long, x)) for v, x in trial]
            assert dependencies(lifted, 257) == ok
            tests += 1
    print(f"Map extension: {tests} subsets at 2 and 257 bits,"
          f" {passed} extend by direct search")


def direct(labels, b, t, ell):
    """Enumerate graphs, then retain only minimal witnesses. Reference is 0."""
    size = 1 << t
    raw = {1 << p for p, label in enumerate(labels) if not label}
    for cols in product(range(size), repeat=b):
        by_label = {}
        for v in range(1, 1 << b):
            p = (v-1)*size+linear(cols, v)
            by_label.setdefault(labels[p], []).append((p, v))
        for group in by_label.values():
            if len(group) < (1 << (ell+1))-1:
                continue
            for s in range(1 << len(group)):
                chosen = [group[i] for i in points(s)]
                if chi(b, mask(v for p, v in chosen)) > ell:
                    raw.add(mask(p for p, v in chosen))
    return {s for s in raw if not any(r != s and r & s == r for r in raw)}


@lru_cache(None)
def graph_shapes(b, t, ell):
    # Only for the six-cell experiment. This enumerates subsets, not maps.
    cells = list(product(range(1, 1 << b), range(1 << t)))
    out = []
    for subset in range(1, 1 << len(cells)):
        chosen = [cells[i] for i in points(subset)]
        if (chi(b, mask(v for v, x in chosen)) > ell and
                dependencies(chosen, t)):
            out.append(subset)
    return out


def count():
    checks = short = isolated = 0
    for whole in range(64):
        actual = list(subsets(whole))
        assert len(actual) == 1 << whole.bit_count()
        assert set(actual) == {v for v in range(64) if v & whole == v}
    for labels in product(range(3), repeat=6):
        minimal = direct(labels, 2, 1, 1)
        support = mask(p for edge in minimal for p in points(edge))
        order = sorted(range(6), key=lambda p: (labels[p], p//2, p % 2))
        good = [s for s in graph_shapes(2, 1, 1)
                if len({labels[p] for p in points(s)}) == 1]
        anchor = mask(p for p in order if not labels[p])
        if 0 < support.bit_count() < 6:
            isolated += 1
        totals = [0]*7
        seen = set()
        for length in range(7):
            for seq in combinations(order, length):
                u = mask(seq)
                assert u not in seen
                seen.add(u)
                delta = 0
                for r in subsets(u):
                    direct_hit = any(w & r == w for w in minimal)
                    test_hit = bool(anchor & r) or any(s & r == s for s in good)
                    assert test_hit == direct_hit
                    delta += (-1)**((u ^ r).bit_count()) * test_hit
                if u & ~support:
                    assert delta == 0
                totals[length] += delta
            ans = sum(totals) % 3
            if length >= support.bit_count():
                assert ans == int(bool(minimal))
                checks += 1
            elif ans != int(bool(minimal)):
                short += 1
        assert len(seen) == 64
    assert (3-3) % 3 == 0 and (3-3+1) % 3 == 1
    assert short and isolated
    print(f"Signed counts: 729 arrays, {checks} adequate budgets,"
          f" {short} failures below the support size, {isolated} proper nonempty supports")


def two_messages():
    # The reference code is 0. At h=0 permit 0 and 1, and at h!=0
    # permit a common 2 and the label 2+h private to that value.
    count = false = 0
    graphs = [tuple((v-1)*4+linear(cols, v) for v in (1, 2, 3))
              for cols in product(range(4), repeat=2)]
    for cols in product(range(4), repeat=2):
        h = [x ^ linear(cols, v) for v, x in product(range(1, 4), range(4))]
        for bits in range(1 << 12):
            labels = [((bits >> p) & 1) if not y else
                      (2 if bits >> p & 1 else 2+y) for p, y in enumerate(h)]
            hits = {p for p, z in enumerate(labels) if not z}
            alien = False
            for a, b, c in graphs:
                if labels[a] == labels[b] == labels[c]:
                    hits.update((a, b, c))
                    if labels[a] > 1:
                        assert {h[a], h[b], h[c]} == {1, 2, 3}
                        alien = True
            assert hits
            if not alien:
                assert all(labels[p] in (0, 1) for p in hits)
            false += alien
            count += 1
    assert 0 < false < count
    print(f"Two messages: {count} shifted arrays, {false} with a witness"
          " missing at the reference, each covering a punctured plane")


def three_messages():
    # Dimension three is the first level for two other colors at ell=1.
    # Check every coloring at the corrected value, including the anchor.
    shapes = [s for s in range(0, 256, 2) if chi(3, s) > 1 and
              all(chi(3, s ^ (1 << v)) <= 1 for v in points(s))]
    assert len(shapes) == 7 and all(s.bit_count() == 3 for s in shapes)
    absent = 0
    for colors in product(range(3), repeat=7):
        if 0 not in colors:
            absent += 1
            assert any(len({colors[v-1] for v in points(s)}) == 1
                       for s in shapes)
    # A size-five circuit in four dimensions needs two parities,
    # even though its points contain no triangle.
    five = mask((1, 2, 4, 8, 15))
    assert chi(4, five) == 2
    assert all(chi(4, s) <= 1 for s in subsets(five) if s != five)
    print(f"Three messages: 2187 colorings, {absent} without the anchor,"
          " five-point witness checked")


def boundary():
    # j=2 and B=3. Five disjoint pairs of bits support five planes.
    planes = [[x << (2*i) for x in range(4)] for i in range(5)]
    def code(v, x):
        if v == x == 0:
            return 0
        for i, plane in enumerate(planes):
            if x in plane:
                return i+1
        return 6+x

    assert not any(code(1, x) == 0 for x in range(1024))
    sizes = []
    for b, ell in ((2, 1), (3, 1), (3, 2)):
        # A critical subset of minimum possible size is minimal.
        shapes = [s for s in range(0, 1 << (1 << b), 2)
                  if chi(b, s) > ell and s.bit_count() == (1 << (ell+1))-1]
        covered = set()
        for s in shapes:
            for plane in planes:
                for cols in product(plane, repeat=b):
                    cells = [(v, linear(cols, v)) for v in points(s)]
                    if len({code(v, x) for v, x in cells}) == 1:
                        covered.update(cells)
        expected = {(v, x) for v in range(1, 1 << b)
                    for plane in planes[:1 if ell == 2 else 5] for x in plane}
        assert covered == expected
        sizes.append(len(covered))
    assert min(sizes) > 4**2
    print(f"Boundary: D=4, at least {sizes} cells in minimal witnesses,"
          " no extra-test match")


def flips():
    quota_checks = 0
    for sizes in product(range(5), repeat=4):
        total = sum(sizes)
        if not total:
            continue
        for changes in range(total+1):
            quota = [a*changes//total for a in sizes]
            left = changes-sum(quota)
            odd = [i for i, a in enumerate(sizes) if a*changes % total]
            for i in odd[:left]:
                quota[i] += 1
            assert sum(quota) == changes
            assert all(0 <= q <= a and abs(q*total-a*changes) < total
                       for q, a in zip(quota, sizes))
            quota_checks += 1

    # Two interval pairs of length two, with arbitrary background bits.
    rng = Random(4891)
    writes = 0
    for free in range(1, 1 << 12):
        chosen = []
        for j in range(4):
            options = free & (3 << (2*j))
            if options:
                chosen.append(options & -options)
        spare = free ^ sum(chosen)
        if len(chosen) != 4 or spare.bit_count() < 2:
            continue
        for q in range(3, free.bit_count()-2):
            start = rng.randrange(1 << 12)
            flag = spare & -spare
            fixed = 0 if start & flag else flag
            extra = q-2-fixed.bit_count()
            fixed |= mask(list(points(spare ^ flag))[:extra])
            for target in range(4):
                result = start ^ fixed
                for j in range(2):
                    parity = (result & (3 << (4*j))).bit_count() & 1
                    index = 2*j + int(parity == (target >> j & 1))
                    result ^= chosen[index]
                assert result & flag and not (result ^ start) & ~free
                assert (result ^ start).bit_count() == q
                assert all((result & (3 << (4*j))).bit_count() % 2 ==
                           (target >> j & 1) for j in range(2))
                writes += 1
    print(f"Edits: {quota_checks} quota assignments, {writes} parity settings")


def bins():
    # Two selected groups, one per bin. Each has two addresses among
    # three possible suffixes. The low mask bits give the tag and payload.
    chosen = ((0, 2), (1, 2))
    def options(tag, payload, ordered):
        for prefix, a, b, x, y in product(range(2), range(3), range(3),
                                           range(2), range(2)):
            if a == b or (ordered and a > b):
                continue
            yield ((3*prefix+a, tag | x << 1),
                   (3*prefix+b, payload | y << 1))

    def effect(records):
        out = [0]*6
        for address, word in records:
            out[address] |= word
        return out

    trials = correct = not_unique = 0
    for y0, y1, t0, t1, z0, z1 in product(range(2), repeat=6):
        y = (y0, y1)
        ref = effect((3*j+chosen[j][i], 2 | (y[j] if i else j))
                     for j in range(2) for i in range(2))
        good = t0 != t1 and (z0, z1) == (y[t0], y[t1])
        for ordered in (True, False):
            matches = sum(effect(u+v) == ref
                          for u, v in product(options(t0, z0, ordered),
                                              options(t1, z1, ordered)))
            if ordered:
                assert matches == int(good)
            else:
                not_unique += matches > 1
        trials += 1
        correct += good
    assert not_unique > 0
    print(f"Bins: {trials} inputs, {correct} unique acceptances,"
          f" {not_unique} inputs with multiple matches without sorting")


def active_blocks():
    for s in range(0, 256, 2):
        if chi(3, s) > 1:
            for i in range(3):
                assert any(not (v >> i & 1) for v in points(s))

    # Each active block has a correct and an incorrect guess. A wrong
    # guess distinguishes versions with different choices of that block.
    active = []
    for u in range(64):
        used = 0
        for p in points(u):
            used |= 1+p//2
        active.append(used)

    def coefficients(labels, wrong):
        keys = [(z, (1+p//2) & wrong) for p, z in enumerate(labels)]
        anchor = mask(p for p, key in enumerate(keys) if key == (0, 0))
        shapes = [s for s in graph_shapes(2, 1, 1)
                  if len({keys[p] for p in points(s)}) == 1]
        delta = [int(bool(anchor & u) or any(s & u == s for s in shapes))
                 for u in range(64)]
        for bit in (1, 2, 4, 8, 16, 32):
            for u in range(64):
                if u & bit:
                    delta[u] = (delta[u]-delta[u ^ bit]) % 3
        return delta

    checks = 0
    for labels in product(range(3), repeat=6):
        by_guess = [coefficients(labels, bad) for bad in range(4)]
        for u, used in enumerate(active):
            for bad in subsets(used):
                if bad:
                    assert by_guess[bad][u] == 0
                checks += 1
            assert sum(by_guess[bad][u] for bad in subsets(used)) == by_guess[0][u]
    rows = (0, 1, 1, 1, 1, 1)
    unpinned = sum(coefficients(rows, bad)[1] for bad in range(4)) % 3
    assert unpinned == 2 and coefficients(rows, 0)[1] == 1
    print(f"Active blocks: {checks} coefficient checks, unpinned control"
          f" gives {unpinned} instead of 1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    geometry()
    maps()
    count()
    two_messages()
    three_messages()
    boundary()
    flips()
    bins()
    active_blocks()
