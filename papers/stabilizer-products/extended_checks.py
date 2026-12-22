"""Finite cross-checks for Sections 4 and 7.1. Run via check.py --check data.

The four-site enumeration stores sets of Paulis as 256-bit integers. The
Shor and product tests work directly with syndrome columns, independently
of the row reduction in check.py. All checks remain active under python -O.
"""

from collections import Counter
from itertools import combinations


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def encoded(indices):
    result = 0
    for i in indices:
        result |= 1 << i
    return result


def echelon(rows):
    """Row basis indexed by leading bit, counted from one."""
    out = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in out:
                out[pivot] = value
                break
            value ^= out[pivot]
    return out


def inside(v, basis):
    while v:
        row = basis.get(v.bit_length())
        if row is None:
            return False
        v ^= row
    return True


def original_basis(rows):
    """Preserve the support of each selected input generator."""
    pivots = {}
    for original in rows:
        v = original
        while v:
            pivot = v.bit_length()
            if pivot not in pivots:
                pivots[pivot] = v
                yield original
                break
            v ^= pivots[pivot]


def span(independent):
    vectors = [0]
    for v in independent:
        vectors += [v ^ u for u in vectors]
    return encoded(vectors)


def symp(a, b, n=4):
    return (((a >> n) & b).bit_count() + ((b >> n) & a).bit_count()) % 2


# All phase-free Paulis on four sites. Each COMM and LOCAL entry is a set.
PAULIS = range(256)
ALL = (1 << 256) - 1
SUPPORT = [(v & 15) | (v >> 4) for v in PAULIS]
COMM = [encoded(w for w in PAULIS if not symp(v, w)) for v in PAULIS]
LOCAL = [encoded(v for v in PAULIS if not SUPPORT[v] & ~a) for a in range(16)]


def perp(vectors):
    result = ALL
    for v in vectors:
        result &= COMM[v]
    return result


def all_spaces():
    # Extend S by each commuting vector outside S, deduplicating entire spans.
    levels = [{1}]  # The zero space contains just the zero vector.
    for _ in range(4):
        next_level = set()
        for space in levels[-1]:
            vectors = list(bits(space))
            for v in bits(perp(vectors) & ~space):
                next_level.add(space | encoded(v ^ u for u in vectors))
        levels.append(next_level)
    require(list(map(len, levels)) == [1, 255, 5355, 11475, 2295], "isotropic counts")
    return sorted(set.union(*levels))


def partitions(n):
    if n == 0:
        yield ()
        return
    for parts in partitions(n - 1):
        site = 1 << (n - 1)
        yield parts + (site,)
        for i in range(len(parts)):
            yield parts[:i] + (parts[i] | site,) + parts[i + 1:]


def check_graph(name, spaces, partitions4):
    edges = [(0, 1), (1, 2), (2, 3)]
    if name == "C4":
        edges.append((0, 3))
    near = [(1 << i) | encoded(a + b - i for a, b in edges if i in (a, b))
            for i in range(4)]
    center = {v: next((i for i in range(4) if not SUPPORT[v] & ~near[i]), None)
              for v in PAULIS}
    candidates = encoded(v for v in PAULIS if center[v] is not None)
    count = Counter()
    for space in spaces:
        checks = list(original_basis(bits(space & candidates)))
        if 2 ** len(checks) != space.bit_count():
            continue
        count["spaces"] += 1
        centralizer = perp(checks)
        k = 4 - len(checks)
        if k:
            distance = min(SUPPORT[v].bit_count() for v in bits(centralizer & ~space))

        # With one site per vertex and radius one, a path visits its two
        # endpoints, which may coincide. Use only sites on the actual routes.
        regions = [1 << i for i in range(4)]
        for v in checks:
            regions[center[v]] |= SUPPORT[v]
        defect = []
        for a, b in edges:
            t = []
            for v in checks:
                i = center[v]
                # Restrict to the site opposite the center on this edge.
                t.append(v & (0b10001 << (a + b - i)) if i in (a, b) else 0)
            if any(symp(t[i], checks[j]) != symp(t[j], checks[i])
                   for i, j in combinations(range(len(checks)), 2)):
                defect.append((a, b))
        if name == "P4":
            require(not defect, ("path symmetry", space))

        for parts in partitions4:
            # An asymmetric edge must be internal to one part.
            if any(not any(c >> a & 1 and c >> b & 1 for c in parts)
                   for a, b in defect):
                count["excluded"] += 1
                continue
            generators = 0
            smaller, max_size = False, 0
            for part in parts:
                region = ball = 0
                for i in bits(part):
                    region |= regions[i]
                    ball |= near[i]
                require(region & ~ball == 0, ("route", name, space, part))
                smaller |= region != ball
                max_size = max(max_size, region.bit_count())
                generators |= centralizer & LOCAL[region]
            w_basis = list(original_basis(bits(generators)))
            w = span(w_basis)
            case = (name, space, parts)
            require(not (space & ~w) and not (w & ~centralizer), ("containment", case))
            require(not (perp(w_basis) & ~w), ("coisotropy", case))
            require(len(w_basis) - len(checks) >= k, ("dimension", case))
            if k:
                require(distance <= max_size, ("distance", case))
            count["admissible"] += 1
            count["strict"] += int(smaller)
    tested = count["admissible"] + count["excluded"]
    require(tested == len(partitions4) * count["spaces"], ("partition count", name))
    return (name, count["spaces"], tested, count["excluded"],
            count["admissible"], count["strict"])


def routed_partitions():
    parts = list(partitions(4))
    require(len(parts) == len(set(parts)) == 15, "partitions of four vertices")
    spaces = all_spaces()
    rows = [check_graph(name, spaces, parts) for name in ("P4", "C4")]
    require(rows[0][1:] == (7846, 117690, 0, 117690, 91138), "P4 count")
    require(rows[1][1:] == (16330, 244950, 73864, 171086, 137658), "C4 count")
    return rows


def torus_direct(side=4):
    """Enumerate local Paulis directly for the toric negative control."""
    n = 2 * side**2

    def edge(x, y, direction):
        return 2 * (side * (y % side) + x % side) + direction

    checks = []
    regions = [(i,) for i in range(n)]
    for x in range(side):
        for y in range(side):
            star = (edge(x, y, 0), edge(x - 1, y, 0),
                    edge(x, y, 1), edge(x, y - 1, 1))
            face = (edge(x, y, 0), edge(x, y + 1, 0),
                    edge(x, y, 1), edge(x + 1, y, 1))
            regions.extend([star, face])
            checks.extend([encoded(star), encoded(face) << n])
    require(not any(symp(a, b, n) for a, b in combinations(checks, 2)), "toric checks")
    # Only the star uses this incidence edge. Its restriction anticommutes
    # with the neighboring face, witnessing an asymmetric crossing matrix.
    q = edge(0, 0, 0)
    require(symp(checks[0] & ((1 << q) | (1 << (q+n))), checks[1], n), "asymmetry")
    local_vectors = set()
    for region in regions:
        vectors = [0]
        for i in region:
            prev = list(vectors)
            for op in (1 << i, 1 << (i + n), (1 << i) | (1 << (i + n))):
                vectors.extend(v ^ op for v in prev)
        local_vectors.update(v for v in vectors if all(not symp(v, g, n) for g in checks))
    rank = len(echelon(local_vectors))
    require(rank == n - 2 == len(echelon(checks)), "direct toric rank")
    require(2 * n - rank > rank, "expected toric failure")
    return [side, n, rank, 2*n-rank, "false"]


def syndrome(v, rows):
    return sum(((v & r).bit_count() & 1) << i for i, r in enumerate(rows))


def seed_matrices():
    """Unordered full rank row sets of positive nullity with no zero column."""
    for p in (2, 3, 4):
        for m in range(1, p):
            for rows in combinations(range(1, 1 << p), m):
                columns = 0
                for r in rows:
                    columns |= r
                if columns != (1 << p) - 1 or len(echelon(rows)) != m:
                    continue
                d = min(v.bit_count() for v in range(1, 1 << p)
                        if not syndrome(v, rows))
                yield p, rows, d


def css_distance(n, detector, trivial):
    """Search by weight, testing both syndrome and stabilizer membership.

    Both seed lengths are at most four. If no logical has weight at most
    four, fail the test instead of silently assigning a distance.
    """
    s = [0] * n
    for bit, row in enumerate(detector):
        for i in bits(row):
            s[i] |= 1 << bit
    for i, a in enumerate(s):
        if not a and not inside(1 << i, trivial):
            return 1
    for i, j in combinations(range(n), 2):
        if s[i] == s[j] and not inside((1 << i) | (1 << j), trivial):
            return 2
    for i, j, k in combinations(range(n), 3):
        if s[i] ^ s[j] == s[k] and not inside((1 << i) | (1 << j) | (1 << k), trivial):
            return 3
    for i, j, k, l in combinations(range(n), 4):
        if (s[i] ^ s[j] ^ s[k] == s[l]
                and not inside((1 << i) | (1 << j) | (1 << k) | (1 << l), trivial)):
            return 4
    raise AssertionError(("no logical of weight at most four", n, detector, trivial))


def product_pairs():
    """Vary both matrices, retaining a histogram by shape and distances."""
    seeds = list(seed_matrices())
    require(len(seeds) == len(set(seeds)) == 362, "seed count")
    histogram = Counter()
    different = both = 0
    for p, a, d1 in seeds:
        for q, b, d2 in seeds:
            m, h = len(a), len(b)
            n = p*q + m*h
            # Here both rectangles use column-major indexing. The repetition
            # tests in check.py use row-major indexing.
            hx = [(row << (p*j)) | sum(1 << (p*q+i+m*t)
                                      for t, f in enumerate(b) if f >> j & 1)
                  for i, row in enumerate(a) for j in range(q)]
            hz = [sum(1 << (i+p*j) for j in range(q) if row >> j & 1)
                  | sum(1 << (p*q+u+m*t) for u, f in enumerate(a) if f >> i & 1)
                  for i in range(p) for t, row in enumerate(b)]
            case = (p, a, q, b)
            require(all((x & z).bit_count() % 2 == 0 for x in hx for z in hz),
                    ("commutation", case))
            xs, zs = echelon(hx), echelon(hz)
            k = n - len(xs) - len(zs)
            require(k == (p-m)*(q-h), ("dimension", case))
            dx, dz = css_distance(n, hz, xs), css_distance(n, hx, zs)
            require((dx, dz) == (d2, d1), ("distances", case, dx, dz, d2, d1))
            histogram[p, m, q, h, k, dx, dz] += 1
            different += dx != dz
            both += p-m > 1 and q-h > 1
    require((sum(histogram.values()), different, both) == (131044, 69074, 1681),
            "ordered pair counts")
    return [(*key, count) for key, count in sorted(histogram.items())]


def kernel_basis(domain, equations):
    """Eliminate syndromes and track their preimages in a given basis."""
    pivots, kernel = {}, []
    for v in domain:
        y = syndrome(v, equations)
        while y and y.bit_length() in pivots:
            old_y, old_v = pivots[y.bit_length()]
            y ^= old_y
            v ^= old_v
        if y:
            pivots[y.bit_length()] = (y, v)
        else:
            kernel.append(v)
    return kernel, len(pivots)


def shor_blocks(p, deletion_ranks):
    """Generalized Shor [[p^2,1,p]] code. Cross-check two eliminations.

    Commuting with ZZ forces the X component to be constant along a row.
    The paired X rows force all Z row parities to agree. At weight below p
    the X component vanishes and all Z parities are even, giving a product
    of ZZ checks. A Z column is a logical of weight p.
    """
    n = p*p
    full = (1 << p) - 1
    xchecks = [(full | (full << p)) << (i*p) for i in range(p-1)]
    zchecks = [3 << (n+i*p+j) for i in range(p) for j in range(p-1)]
    allchecks = xchecks + zchecks
    original = echelon(allchecks)

    def equation(g):
        return (g >> n) | ((g & ((1 << n)-1)) << n)

    def support(g):
        return (g >> n) | (g & ((1 << n)-1))

    eqs = [equation(g) for g in allchecks]
    logical = sum(1 << (n+i*p) for i in range(p))
    require(len(original) == n-1 and all(not syndrome(g, eqs) for g in allchecks),
            ("stabilizers", p))
    require(not syndrome(logical, eqs) and not inside(logical, original), ("distance", p))
    out = []
    for cut in range(1, p):
        for pattern in range(1 << (p-1)):
            case = (p, cut, pattern)
            kept_x = [g for j, g in enumerate(xchecks) if pattern >> j & 1]
            touched = {i for j in range(p-1) if pattern >> j & 1 for i in (j, j+1)}
            large = sum(full << (i*p) for i in touched)
            # One fiber for touched rows, if any. Split each other row at
            # the cut. The auxiliary graph is discrete, with zero-length paths.
            small = [encoded(i*p+j for j in js) for i in range(p) if i not in touched
                     for js in (range(cut), range(cut, p))]
            parts = small + ([large] if large else [])
            require(sum(r.bit_count() for r in parts) == n and sum(parts) == (1 << n)-1
                    and all(s.bit_count() < p for s in small), ("partition", case))
            kept = kept_x + [g for g in zchecks if any(support(g) & ~s == 0 for s in parts)]
            dropped = [g for g in allchecks if g not in kept]
            require(all(any(support(g) & ~s == 0 for s in parts) for g in kept),
                    ("internal checks", case))
            keep_eq = [equation(g) for g in kept]
            drop_eq = [equation(g) for g in dropped]
            local_span, small_span, survivors = [], [], []
            loss = 0
            for region in parts:
                atoms = [1 << (i+t) for i in bits(region) for t in (0, n)]
                w, _ = kernel_basis(atoms, keep_eq)
                local_span.extend(w)
                if region.bit_count() >= p:
                    continue
                small_span.extend(w)
                protected, rank = kernel_basis(w, drop_eq)
                require(all(inside(v, original) for v in protected), ("local kernel", case))
                survivors.extend(protected)
                loss += rank
            require(len(echelon(local_span)) == 2*n-len(echelon(kept)), ("centralizer", case))
            big = large.bit_count()
            small_rank, saved = len(echelon(small_span)), len(echelon(survivors))
            require(small_rank >= n-big and small_rank-saved <= loss, ("rank loss", case))
            rhs = big + loss
            # Each small segment contributes one X syndrome at the cut and
            # one Z syndrome from a discarded X row pair.
            u = len(touched)
            require(loss == 2*len(small) and rhs == p*u + 4*(p-u), ("bound", case))
            require(1 <= rhs <= n, ("physical size", case))
            # The two kinds of fibers are disjoint, so projection onto the
            # complement of the large fiber preserves the small span.
            stats = deletion_ranks(n, 1, p, kept, dropped, parts)
            require(stats[1:6] == (big, small_rank, small_rank, saved, loss),
                    ("elimination disagreement", case))
            out.append((*case, len(kept), len(small), *stats, rhs))
    expected = {5: (64, 52, 20), 7: (384, 336, 28)}
    bounds = [row[-1] for row in out]
    require((len(out), sum(v < n for v in bounds), min(bounds)) == expected[p],
            ("Shor counts", p))
    return out
