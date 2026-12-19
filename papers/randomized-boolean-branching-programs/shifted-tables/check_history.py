"""Finite checks for A quadratic restriction of the entire history (Python 3.10+)."""
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt
from random import Random

from check_escape import pack, rank
from check_coordinates import ball
from check_implication import run, shared_rank
from quadratic_history import History, certificate_list, evaluate


def flat(base, basis):
    points = [base]
    for v in basis:
        points += [p ^ v for p in points]
    return points


def verify(n, gates, events):
    alg = History(n, gates)
    base, basis = alg.run()
    events.update(alg.events)
    assert 10*len(basis) >= 4*n - len(gates)
    inputs = flat(base, basis)
    assert len(set(inputs)) == len(inputs) and max(inputs) < 1 << n
    # Transform every original wire at once, independently of the reduction.
    coeff = [evaluate(n, gates, x) for x in inputs]
    for i in range(len(basis)):
        for mask in range(len(coeff)):
            if mask >> i & 1:
                coeff[mask] ^= coeff[mask ^ (1 << i)]
    assert all(v == 0 for mask, v in enumerate(coeff) if mask.bit_count() > 2)
    return len(inputs)


def check_elimination():
    counts = Counter()
    cases, points = 0, 0
    # All choices of two gates on three inputs, with ordered arguments.
    for a, b in product(range(1, 4), repeat=2):
        for c, d in product(range(1, 5), repeat=2):
            for left, right in product(range(16), repeat=2):
                points += verify(3, [(a, b, left), (c, d, right)], counts)
                cases += 1
    print("Two gates:", cases, "circuits,", points, "restricted inputs")
    assert cases == 36864
    forced = [(1, 2, 8), (3, 4, 8), (7, 5, 8), (8, 6, 8),
              (1, 3, 8), (2, 4, 8), (11, 12, 6)]
    points = verify(6, forced, counts)
    rng = Random(109)
    for _ in range(1200):
        n = rng.randrange(3, 12)
        gates = [(rng.randrange(1, i), rng.randrange(1, i), rng.randrange(1, 15))
                 for i in range(n+1, n+1+rng.randrange(2, 5*n))]
        points += verify(n, gates, counts)
    # A longer run with many affine and nonlinear layers.
    large = [(rng.randrange(1, i), rng.randrange(1, i), rng.choice((6, 9, 8, 7, 4)))
             for i in range(17, 72)]
    points += verify(16, large, counts)
    assert set(counts) == {"exchange", "retire", "affine", "unary", "new pair",
                           "busy paired", "unused paired", "paired equation", "short",
                           "shared child", "product with 1 paired", "product with 2 paired"}
    print("Longer circuits: 1202 cases,", points, "restricted inputs")
    print("Elimination events:", dict(sorted(counts.items())))


def check_readout():
    # A high-density readout of the OR chain with one omitted input.
    n = 12
    gates = [(1, 2, 14)] + [(n+i-2, i, 14) for i in range(3, n)]
    base, basis = History(n, gates).run()
    full = [evaluate(n, gates, x) for x in range(1 << n)]
    values = [full[x] for x in flat(base, basis)]
    checked = 0
    for degree in (1, 2):
        for monomial in combinations(range(n+len(gates)), degree):
            mask = sum(1 << i for i in monomial)
            bad = sum(v & mask != mask for v in full)
            if 0 < bad < (1 << max(0, len(basis) - 2*degree)):
                assert all(v & mask == mask for v in values)
                checked += 1
    assert checked > 0
    print("Readouts:", checked, "sparse exceptions, flat dimension", len(basis))


def check_certificates():
    # All unions of two-input positive products on six variables can
    # be described by graphs. None of the single products is dense.
    n = 6
    gates = [(a, b, 8) for a, b in combinations(range(1, n+1), 2)]
    values = [evaluate(n, gates, x) >> n for x in range(1 << n)]
    probes = list(certificate_list(n, gates, 4, 1))
    assert len(probes) == 16
    covered = 0
    for x in probes:
        covered |= values[x]
    hits = 0
    for mask in range(1 << len(gates)):
        if sum(not (word & mask) for word in values) <= 16:
            assert mask & covered
            hits += 1
    assert hits
    print("Certificate list:", hits, "dense disjunctions,", len(probes), "probes")

    # Minimum certificate degree by ranks on the entire rejection set.
    # Check every function on four variables and the sharp ball examples.
    n = 4
    order = sorted(range(1 << n), key=int.bit_count)
    rows = [pack(x & t == t for t in order) for x in range(1 << n)]
    counts = [sum(v.bit_count() <= i for v in order) for i in range(n+1)]
    worst = [0]*n
    for zero_mask in range((1 << (1 << n))-1):
        zeros = [x for x in range(1 << n) if zero_mask >> x & 1]
        degree = next(j for j, count in enumerate(counts)
                      if rank(rows[x] & ((1 << count)-1) for x in zeros) < count)
        for h in range(n):
            if len(zeros) <= 1 << h:
                worst[h] = max(worst[h], degree)
    assert worst == [next(i for i, v in enumerate(counts) if v > 1 << h)
                     for h in range(n)]
    print("Certificates: 65535 nonzero functions, worst degrees", worst)


def check_padding():
    # epsilon = 1/2. The two-step repair is asymptotic.
    def volume(m, j):
        return sum(comb(m, i) for i in range(j+1))

    def threshold(m):
        v = 0
        for i in range(m+1):
            v += comb(m, i)
            if v > 1 << isqrt(m):
                return i

    repaired = 0
    for n in range(4096, 8192):
        h = isqrt(n)
        k = threshold(n)
        if volume(n, k-1) > 1 << (h-1):
            m = (h+2)**2
            assert m <= 2*n and threshold(m) == k
            assert volume(m, k-1) <= 1 << (h+1)
            repaired += 1
    assert 0 < repaired < 4096
    print("Padding: 4096 lengths,", repaired, "repaired")


def check_obstruction():
    # Identity code and all triples at this small size. For each tag
    # keep exactly the signs attained there. Test without a weight cutoff.
    n = 6
    triples = list(combinations(range(n), 3))
    triples += triples[:32-len(triples)]

    def pattern(x, t):
        return pack((x >> i) & 1 for i in t)

    items = [(i, z) for i, t in enumerate(triples)
             for z in sorted({pattern(i, t), pattern(32+i, t)})]
    wires = [pack(pattern(x, triples[i]) == z for i, z in items) for x in range(64)]
    active = [bits & pack((x & 31) == i for i, z in items)
              for x, bits in enumerate(wires)]
    assert all(v.bit_count() == 1 for v in active)
    assert set(active) == {1 << i for i in range(len(items))}
    spans = {tuple(sorted(flat(0, abc))) for abc in combinations(range(1, 64), 3)
             if abc[0] ^ abc[1] != abc[2]}
    count = 0
    fewest = len(items)
    for span in spans:
        left = set(range(64))
        while left:
            origin = min(left)
            third = 0
            for y in span:
                x = y ^ origin
                left.remove(x)
                third ^= wires[x]
            assert third
            fewest = min(fewest, third.bit_count())
            count += 1
    assert count == 11160
    print("Obstruction:", count, "affine three-flats,", len(items),
          "private terms, min cubic wires", fewest)

    # At sixteen bits the tags also leave room for the weight test.
    triples = list(combinations(range(16), 3))
    triples += triples[:1024-len(triples)]
    for i, t in enumerate(triples):
        attained = {pattern(i + (j << 10), t) for j in range(64)}
        witnesses = {pattern(i + (j << 10), t) for j in range(64)
                     if (i + (j << 10)).bit_count() > 2}
        assert attained == witnesses


def check_log_obstruction():
    # Binary polynomials of length six, at all 256 field points.
    def multiply(x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            x <<= 1
            if x & 256:
                x ^= 0x11B
            y >>= 1
        return value

    def evaluate_word(mask, y):
        v = 0
        for bit in reversed(range(6)):
            v = multiply(v, y) ^ ((mask >> bit) & 1)
        return v

    tables = [[evaluate_word(x, y) for x in range(64)] for y in range(256)]
    # All four-spaces as kernels of pairs of independent functionals.
    spans = {tuple(x for x in range(64)
                   if not ((x & a).bit_count() % 2 or (x & b).bit_count() % 2))
             for a, b in combinations(range(1, 64), 2)}
    assert len(spans) == 651
    worst = min(sum(len({t[x] for x in span}) == 16 for t in tables) for span in spans)
    assert worst >= 256 - 15*5
    print("Evaluation:", len(spans), "four-spaces, min full-rank positions", worst)


def mul(x, y):
    """GF(16) in the basis for X^4+X+1."""
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x >= 16:
            x ^= 19
    return out


def ev(f, z):
    return f[0] ^ mul(z, f[1] ^ mul(z, f[2]))


def check_outer():
    # E=Y^3+2 over GF(16), h=2 and two related polynomials.
    field = range(16)
    assert all(mul(z, mul(z, z)) != 2 for z in field)
    # R(X,Y)=a+bX+cY+dXY. After substitution its degree in X is at most 3.
    tests = [w for w in product(range(2), repeat=4) if any(w)]
    tests += [(0, 2, 3, 1)]  # X(X+1)(X+2)
    roots = [0]*len(tests)
    squared = []
    for f in product(field, repeat=3):
        g = mul(f[0], f[0]), mul(2, mul(f[2], f[2])), mul(f[1], f[1])
        squared.append(pack((g[j] >> i) & 1 for j in range(3) for i in range(4)))
        word = [(ev(f, z), ev(g, z)) for z in field]
        for j, (a, b, c, d) in enumerate(tests):
            hits = sum((a ^ mul(b, x) ^ mul(c, y) ^ mul(d, mul(x, y))) == 0
                       for x, y in word)
            if hits > 4:
                assert hits == 16
                roots[j] += 1
    for i in range(12):
        assert all((v ^ squared[1 << i]) == squared[j ^ (1 << i)]
                   for j, v in enumerate(squared))
    assert roots[-1] == max(roots) == 3
    print("Outer code: 4096 words, 16 relations, max list", max(roots))


def check_inner():
    # A tiny analogue of the code, with two disjoint seed subsets.
    # There is no overlap advice at this size. Test all dense target sets.
    code = [sum(((x & r).bit_count() & 1) << r for r in range(8)) for x in range(8)]
    assert all((u ^ v).bit_count() == 4 for u, v in combinations(code, 2))
    examined = 0
    for target in range(16):
        if target.bit_count() < 2:
            continue
        bad = []
        for i, word in enumerate(code):
            hits = sum((target >> (((word >> x & 1) << 1) | (word >> y & 1))) & 1
                       for x, y in product(range(8), repeat=2))
            if hits < 16:
                bad.append(i)
        assert not bad or bad == [0]
        examined += 1
    print("Inner check:", examined, "dense two-bit targets")


def check_guard():
    # Five input bits, ten override bits. Run the existing sharing rank test.
    for yes in (False, True):
        size = 15
        gates = []

        def op(name, x, y=None):
            gates.append((name, x, y))
            return size + len(gates) - 1

        complements = [op("not", i) for i in range(5)]
        a = complements[0]
        for u in complements[1:]:
            a = op("and", a, u)
        off = op("not", a)
        y = []
        for i in range(10):
            if i in (0, 1, 4):
                w = op("copy", {0: 0, 1: 1, 4: 2}[i])
            elif i in (2, 5):
                w = op("and", y[i-2], y[i-1])
            elif i == 8:
                w = op("xor", y[6], y[7])
            else:
                index = {3: 2, 6: 5, 7: 5, 9: 5 if yes else 8}[i]
                w = op("copy", y[index])
            c = op("and", a, 5+i)
            y.append(op("xor", w, c))
        op("and", off, y[-1])
        net = size, gates, y
        rows = [run(net, 0, v) for v in ball(10, 2)]
        rows += [run(net, u) for u in ball(5, 2) if u]
        rows += [run(net, 1 | (1 << (5+i))) for i in range(10)]
        assert len({pack(v) for v in rows}) == len(rows) and not any(v[-1] for v in rows)
        seen = rank(1 | (pack(v) << 1) for v in rows)
        assert seen == size + sum(name == "and" for name, _, _ in gates)
        all_rows = [run(net, x) for x in range(1 << size)]
        assert all(v[-1] == (yes and (x & 7) == 7) for x, v in enumerate(all_rows))
        full = rank(1 | (pack(v) << 1) for v in all_rows)
        assert full == seen + int(yes)
        low, high = shared_rank(size, gates, rows, 4)
        assert low + 1 == high
        print("Guard:", "yes" if yes else "no", "ranks", seen, full,
              "shared vs free", low, high)


if __name__ == "__main__":
    check_elimination()
    check_readout()
    check_certificates()
    check_padding()
    check_obstruction()
    check_log_obstruction()
    check_outer()
    check_inner()
    check_guard()
