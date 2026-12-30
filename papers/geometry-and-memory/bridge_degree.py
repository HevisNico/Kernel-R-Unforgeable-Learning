"""Exact finite controls for the degree factor and the residual information bound.

Run with Python 3.8 or later. No file inputs or third-party packages.
All enumerations use integers and fractions. The large-field control checks
inequalities symbolically in log2(Q), without constructing a large field.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def projection_check(q, a, m):
    """Test surjectivity by enumerating the image over a prime field."""
    vectors = list(product(range(q), repeat=a))
    kernels = Counter()
    full = 0
    for matrix in product(vectors, repeat=m):
        image = [tuple(sum(x*y for x, y in zip(v, row)) % q for row in matrix)
                 for v in vectors]
        counts = Counter(image)
        if len(counts) != q**m:
            continue
        full += 1
        require(set(counts.values()) == {q**(a-m)}, ("unbalanced", matrix))
        kernels.update(i for i, w in enumerate(image) if not any(w))
    require(full == prod(q**a - q**i for i in range(m)), "wrong full-rank count")
    # A zero report for M identifies each kernel vector with zero in any
    # transported partition. The union of these kernels must cover all vectors.
    require(len(kernels) == q**a and kernels[0] == full, "missed kernel vector")
    rate = F(q**(a-m) - 1, q**a - 1)
    require(0 < rate < F(1, q**m), "unexpected collision rate")
    require(all(F(kernels[i], full) == rate for i in range(1, len(vectors))),
            "collision rate depends on the nonzero vector")
    print(f"{q:2}  {a:2}  {m:2}  {full:9}  {len(kernels)-1:12}  {str(rate):>9}")


def cut_checks():
    """Enumerate cuts, then count actual error labelings per edge support."""
    for name, n, edges in [
        ("K6", 6, list(combinations(range(6), 2))),
        ("K7", 7, list(combinations(range(7), 2))),
        ("K5 x K2", 10, [(x+b, y+b) for b in (0, 5)
                          for x, y in combinations(range(5), 2)]
         + [(i, i+5) for i in range(5)]),
    ]:
        d = 2*len(edges)//n
        require(all(sum(i in edge for edge in edges) == d for i in range(n)),
                "nonregular input")
        # Exactly one side of each proper cut omits vertex n-1.
        cuts = []
        for mask in range(1, 1 << (n-1)):
            s = bin(mask).count("1")
            boundary = sum(((mask >> i) ^ (mask >> j)) & 1 for i, j in edges)
            cuts.append(boundary)
            require(2*boundary >= min(s, n-s), ("small boundary", name, mask))
        require(min(cuts) == d, ("wrong minimum cut", name))
        # Four shift values. Fixing shift zero at the root divides all counts by 4.
        counts = Counter()
        for word in product(range(4), repeat=n-1):
            x = (0,) + word
            support = tuple(k for k, (i, j) in enumerate(edges) if x[i] != x[j])
            counts[support] += 1
            minority = n - max(x.count(c) for c in range(4))
            require(2*len(support) >= min(minority, n//2), ("small support", x))
        for support, count in counts.items():
            if not support:
                require(count == 1, "constant assignments")
                continue
            # Compute the connected components of G minus the support afresh.
            removed = set(support)
            part = list(range(n))
            for k, (i, j) in enumerate(edges):
                if k not in removed and part[i] != part[j]:
                    part = [part[i] if label == part[j] else label for label in part]
            blocks = len(set(part))
            require(d*blocks <= 2*len(support), ("component bound", support))
            require(4*count <= 4**blocks, ("labeling bound", support))
        print(f"{name:8} {len(cuts):6} {d:7} {sum(counts.values()):14,} {len(counts):10,}")

    # Negative control. Two K6 graphs joined by swapping one edge from each
    # stay 5-regular but admit a cut of size two. Regularity alone is insufficient.
    weak = [(i+b, j+b) for b in (0, 6) for i, j in combinations(range(6), 2)
            if (i, j) != (0, 1)] + [(0, 6), (1, 7)]
    cross = sum(i < 6 <= j for i, j in weak)
    require(all(sum(i in edge for edge in weak) == 5 for i in range(12))
            and cross == 2 and 5*2 > 2*cross, "weak-cut control")
    print("Negative control: two joined K6 copies are 5-regular with a 2-edge cut.")


def attack_check():
    """Every matrix word and every possible one-letter change on K4 over F_2."""
    edges = list(combinations(range(4), 2))
    truth = (2, 0, 1, 3)
    # A two-bit state represents a vector. A nonzero row is 1, 2 or 3.
    def report(x, i, j, row):
        return (row, bin(row & (x[i] ^ x[j])).count("1") % 2)

    letters = list(product(range(1, 4), range(2)))
    errors = [(0,) + w for w in product(range(4), repeat=3)]
    candidates = [tuple(x ^ e for x, e in zip(truth, err)) for err in errors]
    mismatch = {}
    for k, (i, j) in enumerate(edges):
        for letter in letters:
            mismatch[k, letter] = [report(x, i, j, letter[0]) != letter
                                   for x in candidates]
    hist = [Counter() for x in candidates]
    unique = changed = sharp = 0
    for rows in product(range(1, 4), repeat=len(edges)):
        word = [report(truth, i, j, r) for (i, j), r in zip(edges, rows)]
        costs = [sum(v) for v in zip(*(mismatch[k, y] for k, y in enumerate(word)))]
        require(costs[0] == 0, "true assignment violates an honest constraint")
        unique += costs.count(0) == 1
        for counter, v in zip(hist, costs):
            counter[v] += 1
        for k, old in enumerate(word):
            for new in letters:
                if new == old:
                    continue
                # The replacement can change the announced matrix as well as its bit.
                new_costs = [c - x + y for c, x, y in
                             zip(costs, mismatch[k, old], mismatch[k, new])]
                best = min(new_costs)
                worst = max(c for c, v in zip(costs, new_costs) if v == best)
                require(best <= 1 and worst <= 2, ("bad minimizer", word, k, new))
                changed += 1
                sharp += worst == 2
    for err, counter in zip(errors, hist):
        ell = sum(err[i] != err[j] for i, j in edges)
        expected = {v: comb(ell, v)*2**v*3**(len(edges)-ell) for v in range(ell+1)}
        require(counter == expected, ("wrong violation histogram", err))
    require(0 < unique < 729 and sharp > 0, "missing positive or negative instance")
    print(f"K4: 729 matrix words, {len(hist)} error histograms modulo translation.")
    print(f"Unique honest solutions up to translation: {unique}/729.")
    print(f"Single-letter replacements: {changed:,}. All minimizers satisfy the bound.")
    print(f"Replacements attaining two original violations for some minimizer: {sharp:,}.")


def residual_check():
    """Condition on transported classes, then enumerate open edges and pins.

    Uniform bits (h,u) emit h_i+h_j, plus h_i+u_i+u_j with probability t
    or an erasure. Sums are modulo two. For 0<t<1 the finest classes are h.
    Conditional on h the remaining measurements give exact open-edge parities.
    """
    edges = list(combinations(range(4), 2))
    bits = list(product(range(2), repeat=4))
    joint = Counter()
    connected = Counter()
    for mask in product(range(2), repeat=6):
        active = [edge for edge, flag in zip(edges, mask) if flag]
        # Conditional on the classes, remove the known h_i from each open report.
        fibers = defaultdict(list)
        for u in bits:
            fibers[tuple(u[i] ^ u[j] for i, j in active)].append(u)
        rank = len(fibers).bit_length() - 1
        require(2**rank == len(fibers) and rank <= len(active), "joint information")
        joint[len(active)] += rank
        for pins in bits:
            reached = {i for i, p in enumerate(pins) if p}
            for _ in range(4):
                for i, j in active:
                    if i in reached or j in reached:
                        reached.update((i, j))
            for rows in fibers.values():
                require(len(rows) == 2**(4-rank), "nonuniform residual word")
                groups = defaultdict(list)
                for x in rows:
                    groups[tuple(x[i] for i in range(4) if pins[i])].append(x)
                for group in groups.values():
                    for i in range(4):
                        ones = sum(x[i] for x in group)
                        if i in reached:
                            require(ones in (0, len(group)), "pinned path not recovered")
                        else:
                            require(2*ones == len(group), "spurious residual signal")
            connected[len(active), sum(pins)] += len(reached)

    print("K4 residual: 64 open-edge masks x 16 pin masks, all posteriors checked.")
    for t in (F(1, 512), F(1, 8)):
        channel = {}
        for x, z in product(range(4), repeat=2):
            d, b = (x ^ z) >> 1, (x >> 1) ^ ((x ^ z) & 1)
            channel[x, z] = {(d, -1): 1-t, (d, b): t}
        alphabet = set().union(*channel.values())
        mu = {y: sum(row.get(y, 0) for row in channel.values())/16 for y in alphabet}
        for x, y in product(range(4), alphabet):
            require(sum(channel[x, z].get(y, 0) for z in range(4)) ==
                    sum(channel[z, x].get(y, 0) for z in range(4)) == 4*mu[y],
                    "unbalanced binary classes")
        kappa = sum(v*v/mu[y] for row in channel.values() for y, v in row.items())/16
        residual = F(0)
        for i, j in product(range(2), repeat=2):
            rows = [channel[x, z] for x, z in channel if x >> 1 == i and z >> 1 == j]
            base = {y: 2*mu[y] for y in alphabet if y[0] == i ^ j}
            lost = 1 - sum(min(row.get(y, 0) for row in rows) for y in base)
            require(lost == t and lost**2/16 <= kappa/2-1, "common mass bound")
            residual += sum((row.get(y, 0)-v)**2/v for row in rows
                            for y, v in base.items())/16
        require(residual == kappa/2-1 == t, "residual chi-square identity")
        info = sum(w*t**k*(1-t)**(6-k) for k, w in joint.items())
        require(info <= 6*t, "joint residual information exceeds the edge budget")
        beta = F(1, 16)
        gain = sum(w*t**k*(1-t)**(6-k)*beta**s*(1-beta)**(4-s)
                   for (k, s), w in connected.items())/4
        require(beta < gain <= beta*(1 + 3*t/(1-2*t)), "path-count bound")
        print(f"t={t}, kappa/2-1={residual}, residual joint bits={info} <= {6*t}.")


def parameter_check():
    """Choose Q=2^b. Use h_2(epsilon) <= 1 to certify the score ratio."""
    print("Large-field inequalities, evaluated exactly with Q = 2^b.")
    print(" D    a    m   epsilon      delta       b   lower bound on E_D/L0    target")
    for d, m in ((5, 4), (5, 40), (5, 400), (6, 4), (9, 40)):
        a = d*m//2 - 1
        eps = F(1, 5*m)
        gap = m - F(2*a, d)
        delta = gap*eps/(8*m)
        power = gap*eps/2 - 2*m*delta
        b = 10*d*m*(d+1)
        require(2*m < a and power > 0 and b*power-d == 1, "union exponent")
        # After the factor 2^(D*n) the failure probability is at most 2^(-n).
        ratio = ((1-eps)*a*b - 1)/(m*b) - 1
        target = F(d, 2)-1
        require(1 < ratio < target, "ratio fails to separate the degree factors")
        print(f"{d:2} {a:4} {m:4} {str(eps):>9} {str(delta):>10} {b:7}"
              f" {str(ratio):>23} {str(target):>9}")
    print("Each displayed union bound is at most 2^(-n) for the stated budget.")


if __name__ == "__main__":
    print("Full-rank matrices over prime fields")
    print(" Q   a   m   matrices  nonzero dirs  collision")
    for params in ((2, 2, 1), (2, 3, 2), (2, 4, 2), (3, 2, 1), (3, 3, 2)):
        projection_check(*params)
    print("Graph      cuts  mincut  rooted errors   supports")
    cut_checks()
    attack_check()
    residual_check()
    parameter_check()
    print("All finite controls passed. They do not prove the asymptotic statements.")
