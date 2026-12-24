#!/usr/bin/env python3
"""Reproduce the finite tables for Local stabilizer codes on Cartesian products.

Python 3.10+ and the standard library suffice. Use --write DIR to generate the
tables or --check DIR to compare them byte for byte. No input data are fetched.
Paulis are integers with X in the low n bits and Z in the next n bits.
"""

import argparse
from collections import Counter
import csv
from io import StringIO
from itertools import combinations
import json
from pathlib import Path
from random import Random

import extended_checks


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def basis(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return list(pivots.values())


def reduce_space(rows, size):
    """Return canonical RREF rows and an ordinary dot-product nullspace basis."""
    echelon = sorted(basis(rows), reverse=True)
    for j in reversed(range(len(echelon))):
        mask = 1 << (echelon[j].bit_length() - 1)
        for i in range(j):
            if echelon[i] & mask:
                echelon[i] ^= echelon[j]
    pivots = {row.bit_length() - 1 for row in echelon}
    kernel = []
    for i in range(size):
        if i not in pivots:
            v = 1 << i
            for row in echelon:
                if row >> i & 1:
                    v ^= 1 << (row.bit_length() - 1)
            kernel.append(v)
    return tuple(echelon), kernel


def contained(x, pivots):
    while x:
        d = x.bit_length()
        if d not in pivots:
            return False
        x ^= pivots[d]
    return True


def index(rows):
    return {r.bit_length(): r for r in basis(rows)}


def elements(rows):
    span = [0]
    for g in rows:
        span += [v ^ g for v in span]
    return set(span)


def swap(x, n):
    return (x >> n) | ((x & ((1 << n) - 1)) << n)


def sp(x, y, n):
    return (x & swap(y, n)).bit_count() & 1


def mask(indices):
    return sum(1 << i for i in set(indices))


def support(x, n):
    return (x | (x >> n)) & ((1 << n) - 1)


def restrict(x, sites, n):
    return x & (sites | sites << n)


def perp(rows, n):
    return reduce_space([swap(g, n) for g in rows], 2*n)[1]


def local_spaces(n, generators, regions):
    g = basis(generators)
    require(not any(sp(a, b, n) for a, b in combinations(g, 2)), "isotropy")
    equations = [swap(x, n) for x in g]
    locals_ = []
    for sites in regions:
        absent = [i for i in range(n) if not (sites >> i & 1)]
        zeros = [1 << j for i in absent for j in (i, i+n)]
        locals_.append(reduce_space(equations + zeros, 2*n)[1])
    w = basis(x for sub in locals_ for x in sub)
    require(len(basis(w + g)) == len(w), "missing generator")
    return locals_, w, perp(w, n)


def direct_path():
    """Exhaust all subspaces with a generating set in radius-one path balls."""
    n = 4
    regions = [0b0111, 0b1110]  # The two end balls are contained in these.
    universe = [p for p in range(1, 256)
                if any(restrict(p, q, n) == p for q in regions)]
    todo, seen = [()], {()}
    histogram = Counter()
    while todo:
        g = todo.pop()
        _, w, wp = local_spaces(n, g, regions)
        # An independent span computation uses all 256 Paulis, with no kernels.
        small = {p for p in universe if all(not sp(p, x, n) for x in g)}
        full = elements(w)
        require(small <= full and elements(basis(small)) == full, "local span")
        raw_perp = {p for p in range(256) if all(not sp(p, x, n) for x in small)}
        require(raw_perp == elements(wp) and raw_perp <= full, "path inclusion")
        histogram[len(g), len(w)] += 1
        if len(g) < n:
            for p in small - elements(g):
                key = reduce_space((*g, p), 8)[0]
                if key not in seen:
                    seen.add(key)
                    todo.append(key)
    require(len(seen) == 7846, "path count")
    return [(s, w, v) for (s, w), v in sorted(histogram.items())]


def product_of(rows, x):
    result = 0
    while x:
        result ^= rows[(x & -x).bit_length()-1]
        x &= x-1
    return result


def solve(columns, rhs):
    """Solve using column operations, retaining the combination used."""
    table = {}
    for i, col in enumerate(columns):
        op = 1 << i
        while col:
            b = col.bit_length()
            if b not in table:
                table[b] = col, op
                break
            v, z = table[b]
            col, op = col ^ v, op ^ z
    out = 0
    while rhs:
        v, z = table[rhs.bit_length()]
        rhs, out = rhs ^ v, out ^ z
    return out


def cycle_case(vertices, checks, centers, size, radius):
    """Assemble exact routed regions, edge matrices and all correction equations."""
    n = len(vertices)
    sites = [mask(i for i, u in enumerate(vertices) if u == v) for v in range(size)]
    regions = sites.copy()
    cuts = [[0] * len(checks) for _ in range(size)]  # e joins e and e+1
    for a, g in enumerate(checks):
        c = centers[a]
        for i, target in enumerate(vertices):
            p = restrict(g, 1 << i, n)
            if not p:
                continue
            step = 1 if (target-c) % size <= size//2 else -1
            v = c
            regions[v] |= 1 << i
            length = 0
            while v != target:
                u = (v + step) % size
                cuts[v if step == 1 else u][a] ^= p
                regions[u] |= 1 << i
                length += 1
                v = u
            require(length <= radius, "path length")
        for v in range(size):
            rhs = restrict(g, sites[v], n) ^ (g if v == c else 0)
            require(cuts[v-1][a] ^ cuts[v][a] == rhs, "incidence identity")
    _, w, wp = local_spaces(n, checks, regions)
    require(len(basis(w+wp)) == len(w), "coisotropy in exact regions")
    omega = []
    nonzero = 0
    singular = 0
    for row in cuts:
        mat = [mask(b for b, h in enumerate(checks) if sp(t, h, n)) for t in row]
        require(all(((x >> b) & 1) == ((y >> a) & 1)
                    for a, x in enumerate(mat) for b, y in enumerate(mat)), "symmetry")
        rank = len(basis(mat))
        nonzero += rank > 0
        singular += 0 < rank < len(checks)
        omega.append(mat)
    changed = 0
    for logical in wp:
        parts = [restrict(logical, sites[v], n) for v in range(size)]
        for e, row in enumerate(cuts):
            z = mask(a for a, t in enumerate(row) if sp(t, logical, n))
            x = solve(omega[e], z)
            require(product_of(omega[e], x) == z, "edge equation")
            adjust = product_of(row, x)
            changed += bool(adjust)
            parts[e] ^= adjust
            parts[(e+1) % size] ^= adjust
        require(product_of(parts, (1 << size)-1) == logical, "reconstruction")
        for v, p in enumerate(parts):
            require(restrict(p, regions[v], n) == p, "piece support")
            require(not any(sp(p, g, n) for g in checks), "piece commutation")
    return [n, len(checks), len(basis(checks)), max(x.bit_count() for x in regions),
            len(w), len(wp), nonzero, singular, changed]


def cycle_cases():
    rng = Random(22122026)
    rows, instances = [], []
    for j in range(300):
        radius = 1+j % 2
        size = 4*radius+1+(j % 4)
        vertices = [v for v in range(size) for _ in range(rng.randrange(1, 4))]
        n = len(vertices)
        balls = [mask(i for i, u in enumerate(vertices)
                      if min((u-v) % size, (v-u) % size) <= radius) for v in range(size)]
        checks, centers = [], []
        for _ in range(8*n):
            c = rng.randrange(size)
            p = restrict(rng.getrandbits(2*n), balls[c], n)
            if p and not any(sp(p, g, n) for g in checks):
                checks.append(p)  # Keep the actual local rows, including dependencies.
                centers.append(c)
        results = cycle_case(vertices, checks, centers, size, radius)
        rows.append([j, size, radius, *results])
        instances.append(dict(id=j, length=size, radius=radius, location=vertices,
                              rows=checks, centers=centers))
    require(sum(row[-1] for row in rows) > 0, "no nontrivial corrections")
    return rows, instances


def torus(size):
    n = 2*size**2

    def e(i, j, vertical):
        return 2*((i % size)*size+(j % size))+vertical

    g, regions = [], []
    for i in range(size):
        for j in range(size):
            star = mask([e(i, j, 0), e(i, j, 1), e(i-1, j, 0), e(i, j-1, 1)])
            face = mask([e(i, j, 0), e(i, j, 1), e(i+1, j, 1), e(i, j+1, 0)])
            g.extend([star, face << n])
            regions.extend([star, face])
    # Each qubit is a variable vertex in the Tanner graph. The balls at those
    # vertices contain just one qubit apiece, already covered by the check balls.
    _, w, wp = local_spaces(n, g, regions)
    require(len(basis(g)) == len(w) == n-2, "torus rank")
    require(len(basis(w+wp)) > len(w), "expected failure at girth four")
    return [size, n, len(w), len(wp), "false"]


def deletion_ranks(n, k, d, kept, dropped, regions):
    """Apply the localization and deletion checks at the original distance."""
    original = index(kept + dropped)
    require(n - len(original) == k, "original dimension")
    bad = mask(i for i in range(n) if any(support(g, n) >> i & 1 for g in dropped))
    local, w, wp = local_spaces(n, kept, regions)
    require(len(basis(w+wp)) == len(w), "partition coisotropy")
    large, small, survivors = 0, [], []
    cost = actual = 0
    for region, rows in zip(regions, local):
        if region.bit_count() >= d:
            large |= region
            continue
        small.extend(rows)
        cost += 2*(region & bad).bit_count()
        # Intersect local centralizers with all dropped commutation equations.
        equations = [mask(i for i, v in enumerate(rows) if sp(v, g, n))
                     for g in dropped]
        actual += len(basis(equations))
        for z in reduce_space(equations, len(rows))[1]:
            v = product_of(rows, z)
            require(contained(v, original), "small surviving Pauli")
            survivors.append(v)
    proj = basis(restrict(v, ((1 << n)-1) ^ large, n) for v in small)
    big = large.bit_count()
    require(len(proj) >= n-big, "complementary dimension")
    require(len(basis(small))-len(basis(survivors)) <= actual <= cost, "rank loss")
    require(k <= big+actual <= big+cost, "deletion bound")
    return (bad.bit_count(), big, len(basis(small)), len(proj),
            len(basis(survivors)), actual, cost)


def shor_deletions():
    """All subsets of the eight checks of the nine-qubit Shor code."""
    n = 9
    checks = [(3 << i) << n for i in (0, 1, 3, 4, 6, 7)] + [63, 63 << 3]
    original = index(checks)
    k = n-len(original)
    require(k == 1, "Shor dimension")
    d = min(support(x, n).bit_count() for x in elements(perp(checks, n))
            if not contained(x, original))
    require(d == 3, "Shor distance")
    out = []
    for removed in range(1 << len(checks)):
        kept = [g for j, g in enumerate(checks) if not (removed >> j & 1)]
        dropped = [g for j, g in enumerate(checks) if removed >> j & 1]
        # Radius-one Tanner routes. Join the four endpoints of every square.
        # Vertices 0..n-1 are qubits, n..n+len(kept)-1 are check centers.
        sets = [{i} for i in range(n+len(kept))]
        scopes = [support(g, n) for g in kept]
        for a, b in combinations(range(len(kept)), 2):
            common = scopes[a] & scopes[b]
            if common.bit_count() >= 2:
                joint = {n+a, n+b} | {i for i in range(n) if common >> i & 1}
                incident = [part for part in sets if part & joint]
                sets = [part for part in sets if not part & joint] + [set.union(*incident)]
        regions = []
        for part in sets:
            region = mask(i for i in part if i < n)
            for i in part:
                if i >= n:
                    region |= scopes[i-n]
            regions.append(region)
        stats = deletion_ranks(n, k, d, kept, dropped, regions)
        out.append([removed, len(kept), len(sets), *stats])
    require(min(row[4] + row[8] for row in out) == n, "nine-site rank bound")
    require(sum(0 < row[4] < n for row in out) == 128, "mixed regions")
    return out


def classical_distance(rows, p):
    return min(x.bit_count() for x in range(1, 1 << p)
               if all((x & a).bit_count() % 2 == 0 for a in rows))


def css_distance(detect, trivial, n, cutoff):
    pivots = index(trivial)
    for weight in range(1, cutoff+1):
        for support_set in combinations(range(n), weight):
            v = mask(support_set)
            if (not any((v & x).bit_count() & 1 for x in detect)
                    and not contained(v, pivots)):
                return weight
    raise AssertionError("no logical up to expected distance")


def rectangular_products():
    """Every unordered independent row set on 2..4 columns, no zero column."""
    out = []
    for p in (2, 3, 4):
        for m in range(1, p):
            for h in combinations(range(1, 1 << p), m):
                if len(basis(h)) < m or any(not any(r >> i & 1 for r in h)
                                            for i in range(p)):
                    continue
                q = 3 if p != 3 else 4
                b = q-1
                f = [3 << i for i in range(b)]  # repetition code on q coordinates
                n = p*q + m*b
                hx, hz = [], []
                for i, row in enumerate(h):
                    for y in range(q):
                        left = mask(x*q+y for x in range(p) if row >> x & 1)
                        right = mask(p*q+i*b+c for c in range(b) if f[c] >> y & 1)
                        hx.append(left | right)
                for x in range(p):
                    for c, row in enumerate(f):
                        left = mask(x*q+y for y in range(q) if row >> y & 1)
                        right = mask(p*q+i*b+c for i in range(m) if h[i] >> x & 1)
                        hz.append(left | right)
                require(not any((a & z).bit_count() & 1 for a in hx for z in hz),
                        "CSS commutation")
                k = n - len(basis(hx)) - len(basis(hz))
                require(k == (p-m)*(q-b), "dimension")
                d1, d2 = classical_distance(h, p), classical_distance(f, q)
                dx = css_distance(hz, hx, n, max(p, q))
                dz = css_distance(hx, hz, n, max(p, q))
                require((dx, dz) == (d2, d1), "directional distances")
                out.append([p, m, " ".join(map(str, h)), q, b, n, k, dx, dz])
    require(len(out) == 362, "matrix count")
    return out


def table(header, rows):
    stream = StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(header.split())
    writer.writerows(rows)
    return stream.getvalue()


def results():
    path_rows = direct_path()
    cycles, instances = cycle_cases()
    tori = [torus(s) for s in (4, 5)]
    require(extended_checks.torus_direct() == tori[0], "toric enumerations disagree")
    products = rectangular_products()
    shor_rows = [row for p in (5, 7) for row in extended_checks.shor_blocks(p, deletion_ranks)]
    return {
        "path.csv": table("stabilizer_rank local_rank spaces", path_rows),
        "cycles.csv": table("id length radius qubits checks rank max_region local_rank "
                            "perp_rank nonzero_edges singular_nonzero_edges corrections", cycles),
        "instances.jsonl": "".join(json.dumps(obj, sort_keys=True, separators=(",", ":"))
                                   + "\n" for obj in instances),
        "deletions.csv": table("removed_mask kept parts bad_sites large_sites small_rank "
                               "projected_rank survivor_rank syndrome_cost site_cost", shor_deletions()),
        "torus.csv": table("side qubits local_rank perp_rank coisotropic", tori),
        "products.csv": table("p1 m1 rows1 p2 m2 active_qubits k dX dZ", products),
        "partitions.csv": table("graph spaces examined excluded admissible strict_region",
                                extended_checks.routed_partitions()),
        "shor_blocks.csv": table("side cut kept_x_mask kept small_regions bad_sites "
                                 "large_sites small_rank projected_rank survivor_rank "
                                 "syndrome_cost site_cost rank_bound", shor_rows),
        "product_pairs.csv": table("p1 m1 p2 m2 k dX dZ pairs",
                                   extended_checks.product_pairs()),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path, help="directory for generated data")
    group.add_argument("--check", type=Path, help="directory of expected files")
    args = parser.parse_args()
    outputs = results()
    if args.write:
        args.write.mkdir(parents=True, exist_ok=True)
    for name, body in outputs.items():
        data = body.encode("utf-8")
        if args.write:
            (args.write / name).write_bytes(data)
        elif args.check:
            require((args.check / name).read_bytes() == data, "mismatch in " + name)
        print(f"{name}: {len(data)} bytes")
    print("All checks passed, including expected failures at the girth boundary.")


if __name__ == "__main__":
    main()
