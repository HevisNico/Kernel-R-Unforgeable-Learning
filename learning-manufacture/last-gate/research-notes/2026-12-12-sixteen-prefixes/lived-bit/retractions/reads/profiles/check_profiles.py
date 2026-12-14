"""Finite audit of the two-colour argument. Python 3.10+, standard library.

All inputs, candidate lists and colourings below are enumerated. The examples
are intentionally small enough to include failed anchor choices. The numeric
entropy checks use base-two logarithms. We use integer masses for the laws.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import log2, isclose
from functools import lru_cache


def entropy(counts):
    total = sum(counts.values())
    return sum(c*log2(total/c) for c in counts.values())/total


def close(x, y):
    assert isclose(x, y, rel_tol=1e-10, abs_tol=1e-10), (x, y)


def bits(mask):
    return [i for i in range(4) if mask >> i & 1]


def run(x):
    # Four blocks. Base probes guarantee coverage. Additional probes may
    # depend on both a local symbol and an incoming boundary state.
    state = 0
    q, traces = [], []
    for i in range(4):
        trace = [i]
        if x[i] == 2:
            trace.append((i+1+state) % 4)
        if i == 0:
            state = int(x[trace[-1]] == 2)
        elif i == 3:
            state ^= int(x[trace[-1]] == 1)
        traces.append(tuple(trace))
        q.append(state)
    visits = tuple(sum(1 << j for j, trace in enumerate(traces) if i in trace)
                   for i in range(4))
    return tuple(q), visits


def pick(group, visits, cap):
    return next((i for i in group if visits[i].bit_count() <= cap), None)


def mass(red, visits, a, b):
    # Unit mass per ordinary colouring. A forced event has inverse-probability
    # mass on compatible colourings. Failure retains the ordinary law.
    if a is None or b is None or visits[a] & visits[b]:
        return 1, False
    if visits[a] & ~red or visits[b] & red:
        return 0, True
    return 1 << (visits[a] | visits[b]).bit_count(), True


def cylinder(x, hidden):
    return tuple((i, v) for i, v in enumerate(x) if i not in hidden)


@lru_cache(None)
def expand(stem):
    fixed = dict(stem)
    return frozenset(product(*[(fixed[i],) if i in fixed else range(3) for i in range(4)]))


def trial(paths, candidates, cap, trim, totals):
    # Candidates are fixed. The colour is side information, sampled conditional
    # on the input. G contains both colours' truncated counts and the boundary states.
    cells = defaultdict(list)
    by_colour = Counter()
    by_header = Counter()
    points = []
    for x, (q, visits) in paths.items():
        a, b = [pick(group, visits, cap) for group in candidates]
        normalizer = 0
        for red in range(16):
            w, ok = mass(red, visits, a, b)
            if not w:
                continue
            normalizer += w
            z = red
            counts = tuple((min(cap+1, (visits[i] & red).bit_count()),
                            min(cap+1, (visits[i] & ~red).bit_count()))
                           for group in candidates for i in group)
            both = 0 if a is None or b is None else visits[a] & visits[b]
            overlap = (bool(both & red), bool(both & ~red))
            g = (z, q, counts, overlap)
            left = tuple(i for i, d in enumerate(visits) if not d & ~red)
            right = tuple(i for i, d in enumerate(visits) if not d & red)
            if ok:
                assert a in left and b in right
                totals['forced'] += w
            else:
                totals['fallback'] += w
            if trim:
                left, right = left[:1], right[:1]
            cell = (g, left, right, cylinder(x, left+right))
            cells[cell].append((x, w))
            by_colour[z] += w
            by_header[g] += w
            points.append((x, g, left, right, cell, w))
        assert normalizer == 16
    total = 16*len(paths)
    totals['cells'] += len(cells)
    hz = entropy(by_colour)
    info = hz - sum(w*(4-log2(w)) for *_, w in points)/total
    assert -1e-9 <= info <= 2*cap+1e-9
    hg = entropy(by_header)-hz
    sizes = {}
    for cell, group in cells.items():
        _, left, right, _ = cell
        # The likelihood ratio is constant on the cell. Uniformity here
        # would fail for a generic input-dependent choice of colours.
        assert len({w for _, w in group}) == 1
        legs = [set(tuple(x[i] for i in foot) for x, _ in group)
                for foot in (left, right)]
        assert len(group) == len(legs[0])*len(legs[1])
        sizes[cell] = tuple(map(len, legs))
        if min(sizes[cell]) > 1:
            totals['two live legs'] += 1
    for side in (0, 1):
        stems = defaultdict(set)
        covered = Counter()
        mask_mass = Counter()
        stem_mass = Counter()
        deficit = 0
        for x, g, left, right, cell, w in points:
            hidden, other = (left, right) if side == 0 else (right, left)
            stem = cylinder(x, hidden)
            stems[g].add(stem)
            covered[g, stem] += 1
            stem_mass[g, stem] += w
            mask_mass[g, stem, other] += w
            deficit += w*(len(hidden)*log2(3)-log2(sizes[cell][side]))
        for g, group in stems.items():
            seen = set()
            for stem in group:
                assert seen.isdisjoint(expand(stem))
                seen.update(expand(stem))
                assert covered[g, stem] <= len(expand(stem))
        uncertainty = entropy(mask_mass)-entropy(stem_mass)
        leakage = sum(w*log2(len(expand(u))/covered[g, u])
                      for (g, u), w in stem_mass.items())/total
        close(deficit/total, uncertainty+leakage)
        assert leakage <= info+hg+1e-9
        if uncertainty > 1e-8:
            totals['positive conditional entropies'] += 1
    totals['lists'] += 1


def check_cells():
    paths = {x: run(x) for x in product(range(3), repeat=4)}
    for h, cap, trim in [(2, 1, False), (1, 2, False), (1, 2, True)]:
        totals = Counter()
        for c in product(range(4), repeat=2*h):
            trial(paths, (c[:h], c[h:]), cap, trim, totals)
        assert totals['forced'] and totals['fallback'] and totals['two live legs']
        assert totals['positive conditional entropies']
        print('Lists of length', h, 'cap', cap, 'trim', trim, dict(sorted(totals.items())))


def examples():
    # Compare locally predictable repeats with a blue block that may
    # reread a red coordinate. Both have the same raw count entropy.
    for n in (1, 2, 3, 4):
        counts, stems, masks = Counter(), Counter(), Counter()
        for x in product(range(3), repeat=2*n):
            a, b = x[:n], x[n:]
            flag = tuple(int(t == 0) for t in b)
            counts[tuple(1+v for v in flag)+tuple(2-v for v in flag)] += 1
            stems[a] += 1
            masks[a, tuple(i for i, v in enumerate(flag) if not v)] += 1
        close(entropy(counts), n*(log2(3)-2/3))
        close(entropy(masks)-entropy(stems), entropy(counts))
        own = Counter(tuple(1+int(v == 0) for v in x)
                      for x in product(range(3), repeat=n))
        close(entropy(own), entropy(counts))
    print('Local and cross-coordinate repeats have equal raw count entropy for 1 to 4 pairs')


def cauchy():
    # Nonzero determinants for every disjoint square cross-block.
    cases = 0
    for n, p in ((4, 11), (6, 37), (8, 67)):
        for s in range(1, n//2+1):
            for a in combinations(range(n), s):
                for b in combinations(sorted(set(range(n))-set(a)), s):
                    mat = [[2*pow(i+j+1, -1, p) % p for j in b] for i in a]
                    for j in range(s):
                        pivot = next(i for i in range(j, s) if mat[i][j])
                        mat[j], mat[pivot] = mat[pivot], mat[j]
                        for i in range(j+1, s):
                            scale = mat[i][j]*pow(mat[j][j], -1, p) % p
                            mat[i] = [(x-scale*y) % p for x, y in zip(mat[i], mat[j])]
                    cases += 1
    print('Full-rank disjoint Cauchy cross-blocks', cases)


def zero_test():
    # Balanced sampling by the zero versus nonzero outcome. Check both the
    # ambient Fourier estimate and the posterior odds on a partition by legs.
    from fractions import Fraction
    p, n = 11, 4
    matrix = [[pow(i+j+1, -1, p) for j in range(n)] for i in range(n)]
    hist = defaultdict(Counter)
    count = Counter()
    for x in product(range(p), repeat=n):
        y = sum(x[i]*sum(matrix[i][j]*x[j] for j in range(n)) for i in range(n)) % p
        event = int(y == 0)
        count[event] += 1
        hist[x[0] % 2, x[2] % 2][event] += 1
    assert min(count.values())*4*p >= p**n
    posterior, mass = 0, 0
    for row in hist.values():
        size = sum(row.values())
        density = Fraction(size, p**n)
        z = Fraction(row[1], size)
        assert (z-Fraction(1, p))**2 * density * p**2 <= 1
        weights = [Fraction(row[i], 2*count[i]) for i in range(2)]
        base = Fraction(count[1], p**n)
        odds = z*(1-base) / (z*(1-base)+(1-z)*base)
        assert odds == weights[1]/sum(weights)
        posterior += odds*sum(weights)
        mass += sum(weights)
    assert posterior == Fraction(1, 2) and mass == 1
    print('Balanced Cauchy zero test on', p**n, 'words with', count[1], 'zeros')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_cells()
    examples()
    cauchy()
    zero_test()
