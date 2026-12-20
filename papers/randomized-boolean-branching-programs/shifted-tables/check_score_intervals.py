"""Deterministic additive counting with shifted dyadic intervals.

Python 3.10+, standard library only. Integer bits are numbered from zero.
Feature((0, m1, ...), rows) holds one integer score and optional residue
labels. A row is (monomial_mask, coefficient_tuple). Use make() to collect
like terms. solve(f, eps) returns a histogram plus a certified additive
bound for every interval at any one specified label simultaneously.
Histogram keys are (score, label1, ...), values [multiplicity, witness].
Divide by the sum of multiplicities for probabilities. No modulus is
used for the first coordinate. An omitted variable can be filled by zero.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, isqrt
from random import Random


@dataclass(frozen=True)
class Feature:
    mods: tuple
    rows: tuple

    def degree(self):
        return max((m.bit_count() for m, _ in self.rows), default=0)

    def variables(self):
        mask = 0
        for m, _ in self.rows:
            mask |= m
        return mask

    def scale(self):
        # The score range is contained in an interval of at most 2**J integers.
        return sum(abs(c[0]) for m, c in self.rows if m).bit_length()

    def value(self, x):
        out = [0]*len(self.mods)
        for mask, coefs in self.rows:
            if x & mask == mask:
                for j, c in enumerate(coefs):
                    out[j] += c
        return normalize(out, self.mods)


def normalize(values, mods):
    return tuple(c % m if m else c for c, m in zip(values, mods))


def make(mods, rows):
    assert mods[0] == 0 and all(m > 0 for m in mods[1:])
    table = defaultdict(lambda: [0]*len(mods))
    for mask, values in rows:
        assert len(values) == len(mods) and mask >= 0
        r = table[mask]
        for j, c in enumerate(values):
            r[j] += c
    return Feature(tuple(mods), tuple((mask, vec) for mask, row in sorted(table.items())
                                     if any(vec := normalize(row, mods))))


def score(terms):
    """Integer polynomial as (mask, coefficient) pairs."""
    return make((0,), ((m, (c,)) for m, c in terms))


def restrict(f, bit, value):
    assert bit > 0 and bit & (bit-1) == 0
    return make(f.mods, ((mask & ~bit, c) for mask, c in f.rows if value or not mask & bit))


def difference(a, b):
    assert a.mods == b.mods
    return make(a.mods, a.rows + tuple((m, tuple(-x for x in c)) for m, c in b.rows))


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def all_words(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def push(hist, key, count, word):
    if count:
        if key in hist:
            hist[key][0] += count
        else:
            hist[key] = [count, word]


def total(hist):
    return sum(data[0] for data in hist.values())


def discrepancy(a, b):
    """Largest absolute interval discrepancy at a single label."""
    den_a, den_b = total(a), total(b)
    columns = defaultdict(dict)
    for x in a.keys() | b.keys():
        columns[x[1:]][x[0]] = a.get(x, (0,))[0]*den_b-b.get(x, (0,))[0]*den_a
    answer = 0
    for changes in columns.values():
        lo = hi = cur = 0
        for x in sorted(changes):
            cur += changes[x]
            lo, hi = min(lo, cur), max(hi, cur)
        answer = max(answer, hi-lo)
    return F(answer, den_a*den_b)


def exact(f):
    hist = {}
    for x in all_words(f.variables()):
        push(hist, f.value(x), 1, x)
    return hist


def linear(f, eps, stats):
    """Independent additions followed by optional quantile rounding.

    Sort by label first. Each label-interval test occupies consecutive
    rows. Each subsequent bit translates the old law or averages two
    translations, contracting the discrepancy.
    """
    hist = {f.value(0): [1, 0]}
    n = f.variables().bit_count()
    quota = max(1, ceil(n/eps))
    err = F(0)
    for bit, vec in f.rows:
        if not bit:
            continue
        assert bit.bit_count() == 1
        new = {}
        for val, (count, word) in hist.items():
            push(new, val, count, word)
            other = normalize((a+b for a, b in zip(val, vec)), f.mods)
            push(new, other, count, word | bit)
        hist = new
        if len(hist) > quota:
            stats["linear_rounds"] += 1
            denom, acc, prior = total(hist), 0, 0
            new = {}
            for val in sorted(hist, key=lambda x: (x[1:], x[0])):
                count, word = hist[val]
                acc += count
                cur = (2*quota*acc+denom)//(2*denom)
                push(new, val, cur-prior, word)
                prior = cur
            err += discrepancy(hist, new)
            hist = new
    assert err <= eps
    return hist, err


def kernel_numerator(j, z):
    """2**j times the sum over scales of max(0, 1-abs(z)/2**level)."""
    z = abs(z)
    low = z.bit_length()
    if low > j:
        return 0
    return ((j+1-low) << j) - z*((1 << (j+1-low))-1)


def kernel_mean(hist, j):
    numerator = sum(count*kernel_numerator(j, y[0]) for y, (count, _) in hist.items()
                    if not any(y[1:]))
    return F(numerator, total(hist) << j)


def up_root(value):
    if not value:
        return F(0)
    assert value > 0
    return F(isqrt((value.numerator << 144)//value.denominator)+1, 1 << 72)


def verify_live(f, mask, pool, bound):
    free = f.variables() & ~mask
    average = F(0)
    for v in all_words(free):
        true, sample = {}, {}
        for a in all_words(mask):
            push(true, f.value(v | a), 1, a)
        for g, (count, word) in pool.items():
            assert word & ~mask == 0
            assert g.value(v) == f.value(word | v)
            push(sample, g.value(v), count, word)
        average += discrepancy(true, sample)
    assert average <= bound*(1 << free.bit_count())


def compress(f, cap, tau, stats=None, check=False):
    """One prescribed cap, with a bound computed from actual comparisons."""
    assert cap >= 1 and tau > 0
    if stats is None:
        stats = Counter()
    j, degree = f.scale(), f.degree()
    levels = j+1
    pool, error, fixed = {f: [cap, 0]}, F(0), 0
    for bit in bits(f.variables()):
        fixed |= bit
        new, odd = {}, []
        for g, (count, word) in pool.items():
            zero, one = (restrict(g, bit, val) for val in range(2))
            if zero == one:
                push(new, zero, count, word)
                continue
            push(new, zero, count//2, word)
            push(new, one, count//2, word | bit)
            if count & 1:
                odd.append((zero, one, word))
        stats["largest_odd"] = max(stats["largest_odd"], len(odd))
        cache = {}
        rho = F(0)

        def gram(a, b, cross=False):
            nonlocal rho
            if a == b:
                return F(levels)
            if (a, b) in cache:
                return cache[a, b]
            if (b, a) in cache:
                return cache[b, a]
            gap = difference(a, b)
            assert gap.degree() < degree
            stats["degree", degree, gap.degree()] += 1
            hist, err = solve(gap, tau/levels, stats)
            assert levels*err <= tau
            rho = max(rho, levels*err)
            value = kernel_mean(hist, j)
            if check:
                raw = kernel_mean(exact(gap), j)
                assert abs(value-raw) <= levels*err
                stats["gram_checks"] += 1
                stats["inexact"] += value != raw
                stats["inexact_cross"] += cross and value != raw
            cache[a, b] = value
            return value

        signed, square = Counter(), F(0)
        for a, b, word in odd:
            estimate = sum((gram(a, u, True)-gram(b, u, True))*s
                           for u, s in signed.items() if s)
            sign = 1 if estimate <= 0 else -1
            square += 2*(levels-gram(a, b)) + 2*sign*estimate
            signed[a] += sign
            signed[b] -= sign
            if sign == 1:
                push(new, a, 1, word)
            else:
                push(new, b, 1, word | bit)
        h = len(odd)
        worst = 2*levels*h + 4*rho*h*(h-1)
        measured = square + 2*rho*h + 4*rho*h*(h-1)
        assert measured >= 0
        error += up_root(F(2*levels, 4*cap*cap)*min(worst, measured))
        pool = new
        assert total(pool) == cap
        stats["largest_pool"] = max(stats["largest_pool"], len(pool))
        if check:
            verify_live(f, fixed, pool, error)
            stats["live_checks"] += 1
    final = {}
    for g, (count, word) in pool.items():
        assert not g.variables()
        push(final, g.value(0), count, word)
    return final, min(F(1), error)


def solve(f, eps=F(1, 8), stats=None):
    """Return one deterministic distribution and a simultaneous interval bound."""
    if stats is None:
        stats = Counter()
    eps = F(eps)
    assert 0 < eps <= 1
    if f.degree() <= 1:
        return linear(f, eps, stats)
    levels, n = f.scale()+1, f.variables().bit_count()
    limit = ceil(8*levels**2*n*n/eps**2)
    tau = eps**2/(16*levels*n*n)
    cap = 1
    while True:
        hist, err = compress(f, cap, tau, stats)
        if err <= eps:
            return hist, err
        if cap == limit:
            # Guaranteed by the a priori inequality, independent of the
            # finite upward rounding used by the diagnostic certificate.
            return hist, eps/2
        cap = min(cap*2, limit)


def check_dyadic():
    identities = covers = 0
    for j in range(5):
        size = 1 << j
        for z in range(-2*size, 2*size+1):
            for x in range(-size, size+1):
                matches = sum((x-s) >> k == (x+z-s) >> k
                              for s in range(size) for k in range(j+1))
                assert matches == kernel_numerator(j, z)
                identities += 1
        for shift in range(size):
            for start in range(-size, size+1):
                for stop in range(start+1, start+size+1):
                    nodes = []
                    for k in range(j+1):
                        step = 1 << k
                        left = start + (shift-start) % step
                        for z in range(left, stop-step+1, step):
                            parent = z - (z-shift) % (2*step)
                            if k == j or parent < start or parent+2*step > stop:
                                nodes.append(range(z, z+step))
                    assert len(nodes) <= 2*(j+1)
                    assert sorted(x for node in nodes for x in node) == list(range(start, stop))
                    covers += 1
    print("shift comparisons", identities, "interval covers", covers)


def verify_result(f, hist, error, truth=None):
    if truth is None:
        truth = exact(f)
    for value, (count, word) in hist.items():
        assert count > 0 and f.value(word) == value
    observed = discrepancy(truth, hist)
    assert observed <= error
    return observed


def check_scores():
    stats = Counter()
    for vec in product((-1, 0, 1), repeat=6):
        f = score(zip((1, 2, 4, 3, 5, 6), vec))
        hist, err = compress(f, 3, F(1, 8), stats, True)
        verify_result(f, hist, err)
    print("ternary quadratics", 3**6)
    rng = Random(144)
    for i in range(32):
        n = 5
        mods = (0,) if i < 16 else (0, 4, (1 << 113)+9)
        rows = [(m, tuple(rng.randint(-9, 9) for _ in mods))
                for m in range(1 << n) if m.bit_count() <= 3+(i % 2)]
        f = make(mods, rows)
        hist, err = compress(f, 3, F(1, 4), stats, True)
        verify_result(f, hist, err)
        hist, err = solve(f, F(1, 4), stats)
        assert err <= F(1, 4)
        verify_result(f, hist, err)
    print("higher-degree examples", 32, "with residue labels", 16)
    # Force approximate comparisons in a degree-two call.
    stress = score([((1 << i) | 1, 1 << (i-2)) for i in range(2, 10)]
                   + [(2, 7), (4, 3), (2 | 4, 5), (8 | 2, 13)])
    before = stats["inexact"]
    for cap in (3, 5, 7, 9):
        hist, err = compress(stress, cap, F(stress.scale()+1, 2), stats, True)
        verify_result(stress, hist, err)
    assert stats["inexact_cross"]
    assert stats["inexact"] > before and stats["linear_rounds"]
    print("live checks", stats["live_checks"], "Gram checks", stats["gram_checks"],
          "inexact", stats["inexact"], "of which cross", stats["inexact_cross"])


def check_binomial():
    n = 40
    weight = (1 << 240)+17
    f = score([(1 << i, weight*(1-n)+1) for i in range(n)]
              + [((1 << i) | (1 << k), 2*weight) for i in range(n) for k in range(i)]
              + [(0, weight*((n//2)**2-4)-n//2)])
    truth = {(weight*((k-n//2)**2-4)+k-n//2,): [comb(n, k), 0] for k in range(n+1)}
    stats = Counter()
    hist, err = compress(f, 1 << 20, F(1, 10000), stats)
    observed = verify_result(f, hist, err, truth)
    assert observed < F(1, 200000) and err < F(12, 1000)
    print("binomial bits", n, "weight bits", weight.bit_length(), "sample rows", len(hist))
    print("worst interval error", observed, "certificate (up, millionths)", ceil(err*10**6))


def scan_rows(n, count, gap=3):
    """First count scans in the construction (gap=1,2 for smaller boards)."""
    side = n + gap
    assert 0 < count <= 2*n*n
    for i in range(count):
        axis = i % 2
        for line in range(side):
            for offset in range(side-1):
                row, col = (line, offset) if axis == 0 else (offset, line)
                a = count + row*side + col
                b = a + (side if axis else 1)
                yield axis, (1 << a) | (1 << b) | (1 << i), 1
        u, v = divmod(i//2, n)
        x = count + (side-min(3, side))*side + u
        y = count + (side-1)*side + v
        yield axis, (1 << x) | (1 << y) | (1 << i), 1+axis


def scan_coordinates(rows):
    terms, horizontal = [], []
    for axis, mask, weight in rows:
        if axis == 0:
            terms.append((mask, (0, weight, 0, 0)))
            horizontal.append((mask, weight))
        else:
            terms.append((mask, (0, 0, weight, 0)))
            for old, c in horizontal:
                terms.append((old | mask, (0, 0, 0, c*weight)))
    return make((0, 4, 4, 4), terms)


def scan_word(rows, x):
    a = b = c = 0
    for axis, mask, weight in rows:
        if x & mask == mask:
            if axis == 0:
                a = (a+weight) % 4
            else:
                b = (b+weight) % 4
                c = (c+a*weight) % 4
    return 0, a, b, c


def grid_data(n, z, t, board):
    # z and t hold the horizontal and vertical switch vectors.
    word = board << (2*n*n)
    for k in range(n*n):
        word |= (z >> k & 1) << (2*k)
        word |= (t >> k & 1) << (2*k+1)
    return word


def check_scans():
    checked = 0
    for n, gap, count in ((1, 1, 2), (1, 2, 2), (2, 1, 4)):
        rows = list(scan_rows(n, count, gap))
        f = scan_coordinates(rows)
        assert f.degree() <= 6
        for word in range(1 << ((n+gap)**2+count)):
            assert scan_word(rows, word) == f.value(word)
            checked += 1
        if gap == n == 1:
            hist, err = compress(f, 3, F(1, 8), check=True)
            verify_result(f, hist, err)
            assert any(scan_word(rows, x) != scan_word(rows[::-1], x) for x in range(64))
    print("small scan products", checked)
    rng = Random(144)
    n, side = 2, 5
    rows = list(scan_rows(n, 2*n*n))
    f = scan_coordinates(rows)
    assert f.degree() == 6
    count = 0
    for z, t in product(range(16), repeat=2):
        background = rng.getrandbits(side**2) & ~((3 << (side*n)) | (3 << (side*(n+2))))
        signs = {}
        for x, y in product(range(4), repeat=2):
            board = background | (x << (side*n)) | (y << (side*(n+2)))
            word = grid_data(n, z, t, board)
            out = scan_word(rows, word)
            assert out == f.value(word)
            signs[x, y] = (out[1]+out[2]) % 2
            count += 1
        for x, y in signs:
            mixed = signs[x, y] ^ signs[x, 0] ^ signs[0, y] ^ signs[0, 0]
            assert mixed == sum((x >> i & 1)*(y >> j & 1)*(z >> (n*i+j) & 1)
                                for i, j in product(range(n), repeat=2)) % 2
    print("full grid products and mixed differences", count)


def check_cycles():
    comparisons = 0
    for m in range(1, 34):
        j = (m-1).bit_length()
        left, right = [], []
        for u in range(m):
            left.append((m-u)*kernel_numerator(j, u))
            right.append(u*kernel_numerator(j, m-u))
            for z in range(m):
                raw = sum(kernel_numerator(j, (z+u+s) % m - (z+s) % m) for s in range(m))
                assert raw == left[-1]+right[-1]
                comparisons += 1
        assert left == sorted(left, reverse=True) and right == sorted(right)
        assert left[0]+right[-1] <= 2*m*(j+1)*(1 << j)
    print("cyclic kernel checks", comparisons)


def check_ranks():
    # For every 4 by 4 binary switch matrix, the row classes of
    # characters have the same size, equal to the left kernel size.
    ranks = Counter()
    for word in range(1 << 16):
        rows = [0]
        for j in range(4):
            vector = word >> (4*j) & 15
            rows += [v ^ vector for v in rows]
        counts = Counter(rows)
        rank = len(counts).bit_length()-1
        assert set(counts.values()) == {1 << (4-rank)}
        ranks[rank] += 1
    assert sum(count << (4-r) for r, count in ranks.items()) == 31*(1 << 12)
    print("switch matrices by rank", *(ranks[i] for i in range(5)))


if __name__ == "__main__":
    check_dyadic()
    check_scores()
    check_binomial()
    check_scans()
    check_cycles()
    check_ranks()
