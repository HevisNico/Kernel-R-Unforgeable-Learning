"""Finite checks for What can one column change?  Python 3.10+.

Run with assertions enabled in the same directory as check_stitch.py.
The projected examples omit the large compiler. The small nine-column
example is an actual family of tables satisfying the promises.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt

from check_stitch import direct, midpoint, pair_data, rank, test_logic, test_selector, test_switch

F = range(3)
BITS = (0, 1)


def profile(patterns, indices):
    """Uniform projection, with multiplicities."""
    counts = Counter(tuple(row[i] for i in indices) for row in patterns)
    return {entry: Q(c, len(patterns)) for entry, c in counts.items()}


def patterns(open_group, missing):
    for w in product(F, repeat=9):
        counts = [w.count((missing+j) % 3) for j in F]
        if open_group:
            if counts[0] == 0 and sorted(counts[1:]) == [4, 5]:
                yield w
        elif counts[0] == 1 and sorted(counts[1:]) == [2, 6]:
            yield w


def check_guards():
    arms = {(state, r): list(patterns(state, r))
            for state in BITS for r in F}
    opened = sum((arms[1, r] for r in F), [])
    closed = sum((arms[0, r] for r in F), [])
    assert (len(opened), len(closed)) == (756, 1512)
    for w in opened:
        assert len(set(F)-set(w)) == 1
    assert all(set(w) == set(F) for w in closed)
    for pair in combinations(range(9), 2):
        a = profile(opened, pair)
        assert a == profile(closed, pair)
        assert sum(a[r, r] for r in F) == Q(16, 36)
    # Condition on the missing color of the selected side. The idle
    # opposite has offsets 0, +1, -1 with weights 7, 1, 1.
    for v in F:
        opposite = 7*arms[1, v] + arms[1, (v+1) % 3] + arms[1, (v+2) % 3]
        for j in range(9):
            counts = profile(opposite, (j,))
            assert counts == profile(arms[0, v], (j,))
            assert counts[v,] == Q(1, 9)
    for k in (9, 81, 729, 6561):
        half = (k-1)//2
        expected = 0
        for d, weight in [(0, k-half), (isqrt(k), half)]:
            assert d < half
            expected += weight*(comb(half+d, 2)+comb(half-d, 2))
        assert Q(expected, k) == comb(half+1, 2)+comb(half, 2) == half**2
    print("guards: 756 open, 1512 closed, 36 identical pair tables, 27 opposite marginals")
    print("mixtures: k = 9, 81, 729, 6561")


# F_9 with basis 1, i and i^2 = -1.
def affine(a, b, x):
    re = (a % 3)*(x % 3) - (a//3)*(x//3) + b % 3
    im = (a % 3)*(x//3) + (a//3)*(x % 3) + b//3
    return re % 3 + 3*(im % 3)


def check_labels():
    n = 3
    perms = [tuple(affine(a, b, j) for j in range(9))
             for a in range(1, 9) for b in range(9)]
    assert len(set(perms)) == 72 and all(len(set(p)) == 9 for p in perms)
    for i, j in combinations(range(9), 2):
        assert len({(p[i], p[j]) for p in perms}) == 72
    signs = [tuple((-1)**((u & w).bit_count() % 2) for w in range(1, 2*n+1))
             for u in range(8)]
    for i, j in combinations(range(2*n), 2):
        assert set(profile(signs, (i, j)).values()) == {Q(1, 4)}
    centers = [tuple((a+i*b+(i == j)) % 3 for i in range(n))
               for a, b, j in product(F, F, range(-1, n))]
    for pair in combinations(range(n), 2):
        assert set(profile(centers, pair).values()) == {Q(1, 9)}
    assert rank(centers) == n
    offsets = [tuple((d == 2*i)-(d == 2*i+1) for i in range(n)) for d in range(9)]
    assert all(sum(x != 0 for x in e) <= 1 for e in offsets)
    for i in range(n):
        assert sum(e[i] != 0 for e in offsets) == 2
    for b in product(BITS, repeat=n):
        chosen = [tuple((c[i]+b[i]*e[i]) % 3 for i in range(n))
                  for c in centers for e in offsets]
        for pair in combinations(range(n), 2):
            assert set(profile(chosen, pair).values()) == {Q(1, 9)}
    pattern = (1,)*5 + (-1,)*4
    translates = [tuple(pattern[i] for i in perm) for perm in perms[:9]]
    assert rank(translates) == 9

    # A subset of the full product suffices for rank. All words below
    # use genuine labels and no internal graph columns.
    def row(triple, c, e, pat, sg, b):
        out = list(triple)
        for i in range(n):
            for side in BITS:
                out.extend((c[i]+side*e[i]+sg[2*i+side]*x) % 3 for x in pat)
        out.extend((c[i]+b[i]*e[i]) % 3 for i in range(n))
        return tuple(out)

    base = [(0, 0, 0), centers[0], offsets[0], translates[0], signs[0]]
    labels = [base[:3]+[pat, sg] for pat in translates for sg in signs]
    labels += [[(a, b, (-a-b) % 3)]+base[1:] for a, b in product(F, repeat=2)]
    labels += [[base[0], c]+base[2:] for c in centers]
    labels += [base[:2]+[e]+base[3:] for e in offsets]
    for b in product(BITS, repeat=n):
        words = [row(*label, b) for label in labels]
        assert rank(words) == 3+19*n-1
        for f, label in zip(words, labels):
            for i in range(n):
                for side in BITS:
                    start = 3+9*(2*i+side)
                    assert set(F)-set(f[start:start+9]) == {(label[1][i]+side*label[2][i]) % 3}
                assert f[-n+i] == (label[1][i]+b[i]*label[2][i]) % 3
    print("labels: 72 affine permutations, 8 sign rows, 8 settings, projected rank 59 of 60")


class TemplatePredictor:
    """One attempt of Theorem 7. Both supplied tables have the same row order.

    low and high specify the all-zero and all-one settings. changing[i]
    is the index of the column for bit i. The caller supplies the requested
    bits through a callback. All template promises are assumed.
    """

    def __init__(self, low, high, changing, terminals):
        self.n = len(low[0])
        self.z = z = terminals[2]
        x, y = terminals[:2]
        labels = {column: i for i, column in enumerate(changing)}
        t = max(sum(a != b for a, b in zip(left, right))
                for left, right in zip(low, high))
        agree, g = pair_data(Counter(low), self.n)
        self.mid, self.radius, cover, _ = midpoint(self.n, x, y, z, agree, g)
        square = 128**2*t*len(cover)
        self.cutoff = min(len(changing), 192*t+isqrt(square)+(isqrt(square)**2 < square))
        self.terms = [(i, j, g[x, i]*g[y, j]/self.n**2)
                      for i, j in product(range(self.n), repeat=2)
                      if g[x, i] and g[y, j]]
        self.fixed_edges = []
        self.switched = []
        for i, j in combinations(range(self.n), 2):
            a = agree[i, j] == 0
            b = all(f[i] != f[j] for f in high)
            if a and b:
                self.fixed_edges.append((i, j))
            elif a != b:
                bit = labels[i] if i in labels else labels[j]
                # Equal colors require the version that permits equality.
                self.switched.append((i, j, bit, int(a)))

    def subcube(self, f):
        if any(f[i] == f[j] for i, j in self.fixed_edges):
            return None
        forced = {}
        for i, j, bit, value in self.switched:
            if f[i] == f[j] and forced.setdefault(bit, value) != value:
                return None
        return forced

    def trial(self, f, read):
        forced = self.subcube(f)
        if forced is None or len(forced) > self.cutoff:
            return None
        if any(read(i) != value for i, value in forced.items()):
            return None
        return Q(1, 3)+sum(w*(int((f[i]+f[j]+f[self.z]) % 3 == 0)-Q(1, 3))
                          for i, j, w in self.terms)

    def attempt(self, read, gain, getrandbits):
        """Return a rational number or None. There is no retry loop.

        For the probabilistic guarantee getrandbits must supply independent
        unbiased bits. A typical source is random.SystemRandom().getrandbits.
        """
        if not 0 < gain <= Q(1, 16):
            raise ValueError("Gain must lie in (0, 1/16].")
        if self.radius <= Q(1, 8)-gain:
            return self.mid
        cache = {}

        def cached_read(i):
            if i not in cache:
                cache[i] = read(i)
            return cache[i]

        total = Q(0)
        for _ in range(1024):
            f = tuple(getrandbits(2) for _ in range(self.n))
            if 3 in f:
                return None
            value = self.trial(f, cached_read)
            if value is None:
                return None
            total += value
        return total/1024




def demo_tables():
    # The closure consists of three isolated terminals and two
    # disjoint triples, each with a single selected edge.
    settings = list(product(BITS, repeat=2))
    tables = {b: [] for b in settings}
    for x, y, a, c, d, e, tag in product(F, F, F, F, F, F, BITS):
        fixed = (x, y, (-x-y) % 3, a, c, d, e)
        options = []
        for i, (left, right) in enumerate(((a, c), (d, e))):
            if left == right:
                options.append(((left+1+tag) % 3,)*2)
            elif i == tag:
                options.append((right, left))
            else:
                options.append((3-left-right,)*2)
        assert sum(u != v for u, v in options) <= 1
        for b in settings:
            tables[b].append(fixed+tuple(options[i][b[i]] for i in BITS))
    return tables


def check_two_bits():
    n = 9
    tables = demo_tables()
    settings = list(tables)
    closures = {}
    for b, table in tables.items():
        edges = {(3+2*i+b[i], 7+i) for i in BITS}
        assert len(set(table)) == len(table) == 1458 and rank(table) == n-1
        assert all(sum(f[:3]) % 3 == 0 for f in table)
        closure = {f for f in product(F, repeat=n)
                   if all(f[u] != f[v] for u, v in edges)}
        closures[b] = closure
        assert len(closure) == 8748 and rank(closure) == n
        for pair in combinations(range(n), 2):
            observed = profile(table, pair)
            assert observed == profile(closure, pair)
            assert len(observed) == (6 if pair in edges else 9)
            if set(pair) <= {0, 1, 2, 7, 8}:
                assert set(observed.values()) == {Q(1, 9)}
        assert direct(dict.fromkeys(closure, 1), n, 0, 1, 2) == Q(1, 3)

    predictor = TemplatePredictor(tables[0, 0], tables[1, 1], (7, 8), (0, 1, 2))
    assert predictor.cutoff == 2
    guesses = list(product(F, repeat=n))
    for b in settings:
        answers = [predictor.trial(f, b.__getitem__) for f in guesses]
        assert {f for f, value in zip(guesses, answers) if value is not None} == closures[b]
        kept = [v for v in answers if v is not None]
        assert sum(kept)/len(kept) == Q(1, 3)
        assert Q(len(kept), len(guesses)) == Q(4, 9)
        assert predictor.attempt(b.__getitem__, Q(1, 16), lambda _: 3) == predictor.mid
    print("individual trials: 78732 word/setting pairs, pass 4/9, conditional mean 1/3")
    hist = Counter()
    for f in set.union(*closures.values()):
        support = [b for b in settings if f in closures[b]]
        free = [set(b[i] for b in support) for i in BITS]
        assert set(product(*free)) == set(support)
        hist[sum(len(vals) == 1 for vals in free)] += 1
    for b in settings:
        sizes = [sum(f not in closures[b[:i]+(1-b[i],)+b[i+1:]] for i in BITS)
                 for f in closures[b]]
        assert Q(sum(sizes), len(sizes)) == Q(2, 3)
    print("actual template: 4 settings, 1458 rows, 8748 closure words, exact P = 1/3")
    print("subcubes: counts by number of forced bits", [hist[i] for i in range(3)])


def probability(scale, a0, a1):
    return (1+2*scale*Q(a0-a1, a0+2*a1))/3


def check_counts():
    # Project the two-mode formula onto just x,y,z. Enumerate the
    # guesses against both selected groups before doing the block count.
    total = set()
    readings = set()
    for b in product(BITS, repeat=3):
        triple_law = Counter()
        for xyz in product(F, repeat=3):
            zero = sum(xyz) % 3 == 0
            triple_law[xyz] += int(zero)
            for u in product(BITS, repeat=3):
                if any(b[i] != u[i] for i in range(3)):
                    continue
                accept = sum(u) % 2 == 1
                for extra in BITS:
                    if (accept and not zero and not extra) or (not accept and zero):
                        triple_law[xyz] += 1
        total.add(sum(triple_law.values()))
        value = direct(triple_law, 3, 0, 1, 2)
        readings.add(value)
        j = sum(b) % 2
        assert value == probability(Q(1, 9), 3-2*j, j)
        assert (value < Q(3, 8)) == bool(j)
    assert total == {27} and len(readings) == 2
    print("triple projection: fixed mass 27, stitched probabilities", *sorted(readings))

    trials = ties = 0
    for q in range(2, 10):
        length = 2**q
        for num in range(112, 145):
            scale = Q(num, 512)
            cutoff = (1-1/(16*scale))*(1+8*length)/3
            bias = int(cutoff)-length-1
            assert 0 <= bias <= 2*length
            ties += cutoff.denominator == 1
            for accepted in range(length+1):
                count = 2*accepted+bias
                a0, a1 = 1+2*(4*length-count), count
                assert a0+2*a1 == 1+8*length
                value = probability(scale, a0, a1)
                assert value != Q(3, 8)
                assert (value < Q(3, 8)) == (2*accepted > length)
                trials += 1
    print(f"majority: {trials} comparisons including {ties} integral cutoff settings")


def rank2(rows):
    pivots = {}
    for value in rows:
        while value:
            bit = value.bit_length()-1
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    return len(pivots)


def expansion_check(side):
    n = side**2
    adj = [0]*n
    for x, y in product(range(side), repeat=2):
        u = side*x+y
        for a, b in ((x+2*y, y), (x+2*y+1, y), (x, y+2*x), (x, y+2*x+1)):
            v = side*(a % side)+b % side
            if v != u:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    histogram = Counter()
    for length in range((n+2)//3, n//2+1):
        for chosen in combinations(range(n), length):
            mask = sum(1 << i for i in chosen)
            if 2*length == n and not (mask & 1):
                continue
            rows = [adj[i] & ~mask for i in chosen]
            r = rank2(rows)
            histogram[r] += 1
            if side == 3:
                # The Walsh rows are orthogonal exactly for different
                # images of the crossing matrix.
                images = Counter()
                for bits in product(BITS, repeat=length):
                    v = 0
                    for bit, row in zip(bits, rows):
                        if bit:
                            v ^= row
                    images[v] += 1
                assert len(images) == 2**r and set(images.values()) == {2**(length-r)}
    assert min(histogram) > 0
    print(f"cuts: {n} vertices, {sum(histogram.values())} unordered balanced cuts, "
          f"binary ranks {min(histogram)} to {max(histogram)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    test_selector()
    test_switch()
    test_logic()
    check_guards()
    check_labels()
    check_two_bits()
    check_counts()
    expansion_check(3)
    expansion_check(4)
