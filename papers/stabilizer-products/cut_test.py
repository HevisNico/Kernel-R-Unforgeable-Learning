#!/usr/bin/env python3
"""Cut-kernel tests on a prescribed host. Python 3.10+ standard library.

Run without arguments for the finite verification suite, or pass --demo.
Use --write DIR to store the three CSV tables or --check DIR to compare them.
The exact search is exponential. Hosts and auxiliary graphs are simple.
Binary vectors use bit zero for the first coordinate. A basis is a tuple of
bitmasks. In the independent Pauli enumeration X occupies the low n bits.
"""
import argparse
import csv
from collections import Counter
from io import StringIO
from itertools import combinations
from pathlib import Path


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def bits(x):
    while x:
        i = x & -x
        yield i.bit_length()-1
        x ^= i


def span(B):
    out = [0]
    for v in B:
        out += [x ^ v for x in out]
    return out


def rref(rows):
    a = {}
    for x in rows:
        while x:
            j = x.bit_length()-1
            if j not in a:
                a[j] = x
                break
            x ^= a[j]
    for j in sorted(a):
        for i in a:
            if i > j and a[i] >> j & 1:
                a[i] ^= a[j]
    return tuple(a[i] for i in sorted(a, reverse=True))


def rank(rows):
    return len(rref(rows))


def null(rows, n):
    R = rref(rows)
    free = ((1 << n)-1) ^ sum(1 << (x.bit_length()-1) for x in R)
    return tuple((1 << j) | sum(1 << (x.bit_length()-1) for x in R if x >> j & 1)
                 for j in bits(free))


def times(rows, x):
    y = 0
    for i in bits(x):
        y ^= rows[i]
    return y


def graph(n, edges):
    g = [0]*n
    for a, b in edges:
        check(0 <= a < n and 0 <= b < n and a != b, "simple graph required")
        g[a] |= 1 << b
        g[b] |= 1 << a
    return tuple(g)


def masks(n, size):
    for sites in combinations(range(n), size):
        yield sum(1 << v for v in sites)


def all_graphs(n):
    E = list(combinations(range(n), 2))
    for label in range(1 << len(E)):
        yield label, graph(n, (E[j] for j in bits(label)))


def balls(G, r):
    B = [1 << i for i in range(len(G))]
    for _ in range(r):
        for j, a in enumerate(B):
            for i in bits(a):
                B[j] |= G[i]
    return B


def kernel(H, S):
    """Basis of vectors x with both x and Hx supported in S."""
    n = len(H)
    outside = list(bits(((1 << n)-1) ^ S))
    return null([1 << i for i in outside] + [H[i] for i in outside], n)


def saturated(G, H, r):
    return rref(x for B in balls(G, r) for x in kernel(H, B))


def locally_generated(G, H, r, W):
    """Direct span test for small n."""
    bs = balls(G, r)
    return rank(x for x in span(W)
                if any(not ((x | times(H, x)) & ~b) for b in bs)) == len(W)


def quotient_dim(H, W, S):
    return rank(W+kernel(H, S))-len(W)


def logical_dim(H, W, S):
    """Cut formula. S is a bitmask."""
    V = (1 << len(H))-1
    return len(H)-len(W)+quotient_dim(H, W, S)-quotient_dim(H, W, V ^ S)


def distance(H, W):
    n = len(H)
    for size in range(1, n+1):
        if any(logical_dim(H, W, S) for S in masks(n, size)):
            return size
    return n+1  # infinity for a zero-logical-qubit code


def subspaces(n):
    seen, todo = {()}, [()]
    while todo:
        W = todo.pop()
        yield W
        for v in range(1, 1 << n):
            new = rref(W+(v,))
            if new not in seen:
                seen.add(new)
                todo.append(new)


def bipartitions(H):
    for a in range(1 << (len(H)-1)):
        if all(not (H[i] & (a if a >> i & 1 else ~a)) for i in range(len(H))):
            yield a


def split(W, a):
    return rank([x & a for x in W]+list(W)) == len(W)


def optimum(G, r, d, css=False):
    """Return k and a witness (H,W). Exhaustive. Intended for tiny hosts."""
    n = len(G)
    check(r >= 0 and d >= 1 and n >= 1, "invalid input")
    best, witness = 0, None
    forced = d > max(b.bit_count() for b in balls(G, r))
    spaces = None if forced else list(subspaces(n))
    for _, H in all_graphs(n):
        parts = list(bipartitions(H)) if css else []
        if css and not parts:
            continue
        for W in ([saturated(G, H, r)] if forced else spaces):
            if n-len(W) <= best or (css and not any(split(W, a) for a in parts)):
                continue
            if not forced and not locally_generated(G, H, r, W):
                continue
            if all(not logical_dim(H, W, S) for h in range(1, min(n+1, d))
                   for S in masks(n, h)):
                best, witness = n-len(W), (H, W)
    return best, witness


def pauli_profiles(n):
    """Independent enumeration by adjoining commuting Pauli rows."""
    V = (1 << n)-1
    weights = [(a | (a >> n)) & V for a in range(1 << (2*n))]
    key = [((a & V) << n) | (a >> n) for a in range(1 << (2*n))]
    configurations = {}
    seen, todo = {()}, [()]
    while todo:
        S = todo.pop()
        members = set(span(S))
        pure = all((x & V) in members for x in S)
        new = [a for a in range(1, len(key))
               if a not in members and all((key[a] & z).bit_count() % 2 == 0 for z in S)]
        if len(S) < n:
            d = min(weights[a].bit_count() for a in new)
            for a in new:
                R = rref(S+(a,))
                if R not in seen:
                    seen.add(R)
                    todo.append(R)
        else:
            d = n+1
        # Retain exact rows for locality. Group by their support in a basis of S.
        sig = tuple(weights[a] for a in span(S))
        configurations[sig, pure] = max(d, configurations.get((sig, pure), 0))
    return configurations, len(seen)


def cut_profiles(n):
    """No Pauli checks here. Use only binary cuts and subspaces."""
    configurations = {}
    spaces = list(subspaces(n))
    for _, H in all_graphs(n):
        parts = list(bipartitions(H))
        K = [kernel(H, s) for s in range(1 << n)]
        for W in spaces:
            q = [rank(W+c)-len(W) for c in K]
            d = min((i.bit_count() for i in range(1 << n)
                     if n-len(W)+q[i]-q[((1 << n)-1) ^ i]), default=n+1)
            pure = any(split(W, a) for a in parts)
            sig = tuple(x | times(H, x) for x in span(W))
            configurations[sig, pure] = max(d, configurations.get((sig, pure), 0))
    return configurations


def profile_on_host(G, items):
    n = len(G)
    bs = balls(G, 1)
    allowed = [any(not (x & ~b) for b in bs) for x in range(1 << n)]
    best = [[0]*n for _ in range(2)]
    for (sig, pure), d in items.items():
        m = len(sig).bit_length()-1
        if n == m or rank(i for i, x in enumerate(sig) if allowed[x]) != m:
            continue
        for j in range(1+int(pure)):
            for t in range(d):
                best[j][t] = max(best[j][t], n-m)
    return best


def comparison():
    table = []
    for n in range(1, 5):
        cut = cut_profiles(n)
        direct, count = pauli_profiles(n)
        for label, G in all_graphs(n):
            x = profile_on_host(G, cut)
            y = profile_on_host(G, direct)
            check(x == y, f"mismatch on {n}, {label}")
            for d in range(1, n+1):
                table.append([n, label, count, d, x[0][d-1], x[1][d-1]])
    return table

def five_sites():
    """Distance at least three. The dimension argument in the note gives k <= 1."""
    n, V = 5, 31
    signatures = set()
    count = 0
    for _, H in all_graphs(n):
        ks = {s: kernel(H, s) for h in (2, 3) for s in masks(n, h)}
        for w in range(1, V+1):
            # For a hyperplane W=w^perp, quotient dimension is zero or one.
            def q(s):
                return any((w & t).bit_count() & 1 for t in ks[s])
            if not all(not q(s) and q(V ^ s) for s in masks(n, 2)):
                continue
            count += 1
            W = null([w], n)
            check(not any(split(W, a) for a in bipartitions(H)), "five-site CSS")
            sig = tuple(x | times(H, x) for x in span(W))
            signatures.add(sig)
    rows = []
    for label, G in all_graphs(n):
        B = set(balls(G, 1))
        expected = V in B or sum(b.bit_count() == 4 for b in B) >= 2
        allowed = [any(not (x & ~b) for b in B) for x in range(32)]
        got = any(rank(i for i, t in enumerate(sig) if allowed[t]) == 4
                  for sig in signatures)
        check(got == expected, "five-site ball rule")
        rows.append([label, label.bit_count(), int(V in B),
                     sum(b.bit_count() == 4 for b in B), int(got)])
    return rows, count


def torus(L=6):
    """Fixed check centers and one qubit per edge of a periodic square grid."""
    ecount = 2*L*L
    n = 2*ecount
    def e(i, j, vertical):
        return 2*((i % L)*L+j % L)+vertical
    stars, faces, E = [], [], []
    for i in range(L):
        for j in range(L):
            stars.append(sum(1 << x for x in
                             [e(i,j,0), e(i,j,1), e(i-1,j,0), e(i,j-1,1)]))
            faces.append(sum(1 << x for x in
                             [e(i,j,0), e(i,j,1), e(i+1,j,1), e(i,j+1,0)]))
    for j, a in enumerate(stars+faces):
        E.extend((i, ecount+j) for i in bits(a))
    G = graph(n, E)
    R = rref(stars)
    piv = sum(1 << (x.bit_length()-1) for x in R)
    H = graph(n, ((a.bit_length()-1, i) for a in R for i in bits(a & ~piv)))
    W = rref([x & piv for x in stars]+[x & ~piv for x in faces]+
             [1 << i for i in range(ecount, n)])
    check(split(W, piv), "CSS grading")
    # Enumerate kernel vectors directly on the small balls.
    bs = balls(G, 1)
    local = rref(x for b in bs for x in span([1 << i for i in bits(b)])
                 if not times(H, x) & ~b)
    check(W == local and len(W) == n-2, "saturated torus witness")
    labels = null(W, n)
    tags = [sum(1 << (j+n) for j, z in enumerate(labels) if (z >> i) & 1)
            for i in range(n)]
    def cut_value(S):
        # q(S) is the rank gain from appending the quotient labels to the cut.
        sites = list(bits(S))
        cross = [H[i] & ~S for i in sites]
        a = rank(cross)
        u = rank((H[i] & ~S) | tags[i] for i in sites)-a
        # The annihilator of K(S^c) is spanned by e_i,H_i with i in S.
        v = rank(cross+[(z & ~S) for z in labels])-a
        return len(labels)+u-v
    # Ignore fixed qubits. Test every connected support of size at most five
    # in the active interaction graph, then exhibit a logical loop of size six.
    adj = [a & ((1 << ecount)-1) for a in balls(G, 2)[:ecount]]
    level = {1 << i for i in range(ecount)}
    sizes = []
    for size in range(1, L):
        sizes.append(len(level))
        if size <= 2:
            check(all(cut_value(s) == logical_dim(H, W, s) for s in level), "cut shortcut")
        check(all(cut_value(s) == 0 for s in level), "toric short logical")
        if size+1 < L:
            level = {s | (1 << j) for s in level for i in bits(s) for j in bits(adj[i] & ~s)}
    loop = sum(1 << e(i, 0, 0) for i in range(L))
    check(cut_value(loop) == logical_dim(H, W, loop) > 0, "toric loop")
    return sizes


def pure_distance(detect, stabilizers, n, limit):
    checks = rref(stabilizers)
    for h in range(1, limit+1):
        for w in masks(n, h):
            if all(not ((x & w).bit_count() & 1) for x in detect):
                if rank(checks+(w,)) > len(checks):
                    return h
    raise AssertionError("no logical found up to cutoff")


def twist_example(L, sign, offset):
    """K4 incidence with the fourth vertex equation omitted. Twist one incidence."""
    E = list(combinations(range(4), 2))
    p, q = len(E), 3
    n = (p+q)*L
    dxrows = [0]*(q*L)
    dzrows = [0]*(p*L)
    for b in range(q):
        for j in range(L):
            dxrows[b*L+j] = (1 << ((p+b)*L+j)) | (1 << ((p+b)*L+(j-1) % L))
    for a, edge in enumerate(E):
        for i in range(L):
            dzrows[a*L+i] = (1 << (a*L+i)) | (1 << (a*L+(i+1) % L))
            for b in edge:
                if b == q:
                    continue
                t, s = (offset, sign) if a == 0 and b == 0 else (0, 1)
                v = (s*i+t) % L
                f = (v-(s == -1)) % L
                dxrows[b*L+v] |= 1 << (a*L+i)
                dzrows[a*L+i] |= 1 << ((p+b)*L+f)
    check(all((x & z).bit_count() % 2 == 0 for x in dxrows for z in dzrows), "commutation")
    k = n-rank(dxrows)-rank(dzrows)
    dx = pure_distance(dzrows, dxrows, n, L)
    dz = pure_distance(dxrows, dzrows, n, 3)
    check(k == p-q and min(L, 3) <= dx <= L and dz == 3, "twisted distance")
    return [L, sign, offset, n, k, dx, dz]


def csv_text(header, rows):
    s = StringIO()
    w = csv.writer(s, lineterminator="\n")
    w.writerow(header.split())
    w.writerows(rows)
    return s.getvalue()


def check_generators():
    """Verify the four printed Pauli strings independently, including support."""
    rows = ["IXZZX", "IZYYZ", "XIXZZ", "ZIZYY"]
    X = [sum(1 << i for i, t in enumerate(w) if t in "XY") for w in rows]
    Z = [sum(1 << i for i, t in enumerate(w) if t in "ZY") for w in rows]
    G = graph(5, [(u, v) for u in range(2) for v in range(2, 5)])
    H = graph(5, [(i, (i+1) % 5) for i in range(5)])
    check(rank(X) == 4 and all(x.bit_count() % 2 == 0 for x in X), "X projection")
    check(all(times(H, x) == z for x, z in zip(X, Z)), "graph representation")
    check(all(not ((x | z) & ~balls(G, 1)[b])
              for x, z, b in zip(X, Z, [1, 1, 0, 0])), "listed supports")
    check(all((times(X, x) & times(Z, y)).bit_count() % 2
              == (times(Z, x) & times(X, y)).bit_count() % 2
              for x in range(16) for y in range(16)), "listed commutators")
    check(not any(all(((a & z) ^ (b & x)).bit_count() % 2 == 0 for x, z in zip(X, Z))
                  for a in range(32) for b in range(32) if 0 < (a | b).bit_count() <= 2),
          "unexpected undetected error of weight one or two")


def checks_on_transport():
    """All physical dihedral matchings for cycle lengths six through 59."""
    for m in range(6, 60):
        length = 2*(m//2)
        for t in range(m):
            for sign in (-1, 1):
                for i in range(length):
                    ideal = (sign*i+t) % m
                    image = (sign*i+2*(t//2)) % length
                    change = abs(image-ideal)
                    check(min(change, m-change) <= 2 and (i-image) % 2 == 0, "transport")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opt = parser.add_mutually_exclusive_group()
    opt.add_argument("--write", type=Path)
    opt.add_argument("--check", type=Path)
    opt.add_argument("--demo", action="store_true")
    args = parser.parse_args()
    check_generators()
    if args.demo:
        G = graph(5, [(u, v) for u in range(2) for v in range(2, 5)])
        H = graph(5, [(i, (i+1) % 5) for i in range(5)])
        W = null([31], 5)
        check(locally_generated(G, H, 1, W) and distance(H, W) == 3, "five-site demo")
        print("K(2,3), radius 1. Graph C5 and even subspace give [[5,1,3]].")
        return
    checks_on_transport()
    small = comparison()
    print("Matched two independent calculations for", len(small), "host-distance pairs in each class.")
    five, count = five_sites()
    print("Five-site graph-hyperplane pairs passing distance:", count)
    print("Five-site hosts by edge count and feasibility:", sorted(Counter((a[1],a[4]) for a in five).items()))
    sizes = torus()
    print("144-site toric witness. Connected support counts:", sizes)
    tw = [twist_example(L, s, t) for L in (3, 4) for s in (-1, 1) for t in range(L)]
    print("Twisted tests by (L,dX,dZ):", sorted(Counter((a[0], a[5], a[6]) for a in tw).items()))
    data = {"hosts.csv": csv_text("n edge_mask isotropic_spaces target_distance k_stab k_css", small),
            "five.csv": csv_text("edge_mask edges full_ball distinct_four_balls k_at_distance_three", five),
            "twists.csv": csv_text("length sign offset active_qubits k dX dZ", tw)}
    if args.write:
        args.write.mkdir(parents=True, exist_ok=True)
    for name, body in data.items():
        raw = body.encode("utf-8")
        if args.write:
            (args.write/name).write_bytes(raw)
        if args.check:
            check((args.check/name).read_bytes() == raw, name+" changed")
    print("All checks passed.")


if __name__ == "__main__":
    main()
