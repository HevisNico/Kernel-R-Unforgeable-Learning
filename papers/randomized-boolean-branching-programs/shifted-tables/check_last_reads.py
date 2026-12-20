"""Deterministic additive approximation for fixed-read oblivious programs.

Python 3.10+, standard library only. A program is (width, start, layers).
A layer (i, a, b) sends state q to a[q] or b[q] according to bit i.
solve(program, epsilon) returns (mass, words, certificate), with exact
rational probabilities and one actual input for every represented state.
All input words are integers. Unused bits are set to zero.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt
from random import Random


def run(program, word):
    _, state, layers = program
    for bit, left, right in layers:
        state = (right if word >> bit & 1 else left)[state]
    return state


def last_reads(program):
    return {i: t for t, (i, a, b) in enumerate(program[2])}


def multiplicity(program):
    return max(Counter(i for i, a, b in program[2]).values(), default=0)


def distribution(histories, width):
    """histories[state] is [count, representative] with a common denominator."""
    total = sum(v[0] for v in histories.values())
    mass = tuple(F(histories.get(i, (0,))[0], total) for i in range(width))
    return mass, {q: v[1] for q, v in histories.items()}


def push(table, key, weight, word):
    if weight:
        if key in table:
            table[key][0] += weight
        else:
            table[key] = [weight, word]


def once(program):
    """Exact read-once dynamic program. The input variables must be distinct."""
    w, start, layers = program
    hist = {start: [1, 0]}
    for i, a, b in layers:
        new = {}
        for q, (weight, x) in hist.items():
            push(new, a[q], weight, x)
            push(new, b[q], weight, x | (1 << i))
        hist = new
    return (*distribution(hist, w), F(0))


def restrict(program, fixed, word):
    """Compose fixed transitions. Keep every live test, even a redundant one."""
    w, start, layers = program
    remaining = []
    tail = tuple(range(w))
    for i, a, b in reversed(layers):
        if fixed >> i & 1:
            edge = b if word >> i & 1 else a
            tail = tuple(tail[j] for j in edge)
        else:
            remaining.append((i, tuple(tail[j] for j in a), tuple(tail[j] for j in b)))
            tail = tuple(range(w))
    return w, tail[start], tuple(reversed(remaining))


def signature(program, intern):
    """A sufficient test for equality on all live words, valid with rereads."""
    w, start, layers = program
    names = tuple(range(w))
    for i, a, b in reversed(layers):
        nxt = []
        for u, v in zip(a, b):
            x, y = names[u], names[v]
            nxt.append(x if x == y else intern.setdefault((i, x, y), w+len(intern)))
        names = tuple(nxt)
    return names[start]


def paired(left, right):
    w, p, a = left
    w2, q, b = right
    assert w == w2 and len(a) == len(b)
    layers = []
    for (i, a0, a1), (j, b0, b1) in zip(a, b):
        assert i == j
        layers.append((i, tuple(x*w+y for x in a0 for y in b0),
                       tuple(x*w+y for x in a1 for y in b1)))
    return w*w, p*w+q, tuple(layers)


def upper_root(value):
    """Upper bound within 2^-60 of a nonnegative rational square root."""
    if not value:
        return F(0)
    assert value > 0
    return F(isqrt((value.numerator << 120)//value.denominator)+1, 1 << 60)


def compress(program, cap, tau=F(1, 16), stats=None, check=False):
    """Run one prescribed list size, returning an a posteriori bound.

    Recursive comparisons call solve at the requested precision. The bound
    is in expected l1 distance. The optional tiny-instance check directly
    recomputes every comparison and every intermediate distribution.
    """
    w, start, layers = program
    last = last_reads(program)
    k = multiplicity(program)
    assert cap >= 1 and tau > 0
    if stats is None:
        stats = Counter()
    stats["calls", k] += 1
    if k <= 1:
        return once(program)

    fixed, support, error = 0, {0: cap}, F(0)
    for t, (bit, _, _) in enumerate(layers):
        if last[bit] != t:
            continue
        fixed |= 1 << bit
        prefix = (w, start, layers[:t+1])
        intern, programs, cache = {}, {}, {}
        grouped, odd = {}, []

        def child(word):
            p = restrict(prefix, fixed, word)
            name = signature(p, intern)
            if name not in programs:
                programs[name] = p
            return name

        def agreement(x, y):
            if x == y:
                return F(1)
            key = min(x, y), max(x, y)
            if key not in cache:
                joint = paired(programs[x], programs[y])
                assert multiplicity(joint) < k
                stats["pairs", k, multiplicity(joint)] += 1
                mass, _, cert = solve(joint, tau, stats=stats)
                result = sum(mass[q*w+q] for q in range(w))
                assert cert <= tau
                if check:
                    raw = exact(joint)[0]
                    assert abs(result-sum(raw[q*w+q] for q in range(w))) <= tau
                cache[key] = result
            return cache[key]

        for word, count in sorted(support.items()):
            other = word | (1 << bit)
            x, y = child(word), child(other)
            if x == y:
                push(grouped, x, count, word)
                continue
            push(grouped, x, count//2, word)
            push(grouped, y, count//2, other)
            if count & 1:
                odd.append((x, y, word, other))

        signed = Counter()
        square = F(0)
        h = len(odd)
        stats["odd"] += h
        stats["max_odd"] = max(h, stats["max_odd"])
        for x, y, zero, one in odd:
            score = sum(c*(agreement(x, u)-agreement(y, u))
                        for u, c in signed.items() if c)
            sign = 1 if score <= 0 else -1
            square += 2*(1-agreement(x, y)) + 2*sign*score
            signed[x] += sign
            signed[y] -= sign
            if sign == 1:
                push(grouped, x, 1, zero)
            else:
                push(grouped, y, 1, one)

        # The diagonal contributes 2(1-G_xy), with error at most 2*tau.
        # For k=2 all comparisons are exact. The independent worst-case
        # certificate ignores the favorable terms in the actual square.
        rho = tau if k > 2 else F(0)
        worst = 2*h + 4*rho*h*(h-1)
        measured = square + 2*rho*h + 4*rho*h*(h-1)
        assert measured >= 0
        error += upper_root(F(w, 4*cap*cap)*min(worst, measured))
        support = {x: count for count, x in grouped.values()}
        assert sum(support.values()) == cap
        if check:
            verify_prefix(prefix, fixed, support, error)
            stats["verified"] += 1

    final = {}
    for x, weight in support.items():
        push(final, run(program, x), weight, x)
    return (*distribution(final, w), error)


def solve(program, epsilon=F(1, 8), stats=None):
    """Polynomial for fixed multiplicity. Cap doubling is optional."""
    epsilon = F(epsilon)
    assert 0 < epsilon <= 1
    if stats is None:
        stats = Counter()
    w = program[0]
    n = len(last_reads(program))
    if multiplicity(program) <= 1:
        return compress(program, 1, stats=stats)
    # A finite shortcut for large paired state spaces on tiny domains.
    if w >= 64 and n <= 7:
        stats["exact_small"] += 1
        return (*exact(program), F(0))
    # Reserve slack for rounding upper roots in the diagnostic bound.
    cap_limit = ceil(4*w*n*n/(epsilon*epsilon))
    tau = epsilon*epsilon/(8*w*n*n)
    cap = 1
    while True:
        mass, words, bound = compress(program, cap, tau, stats)
        if bound <= epsilon:
            return mass, words, bound
        if cap == cap_limit:
            # The analytic bound is epsilon/2 even if fixed-precision
            # rounding enlarged the diagnostic certificate.
            return mass, words, epsilon/2
        cap = min(cap*2, cap_limit)


def reply(program, accepting, r, h):
    """Select one bit disagreeing on at least 2^h of the 2^r tapes.

    For h=floor(r^gamma) with fixed gamma<1, the exact fallback applies
    only at bounded lengths. The remaining answer bits are arbitrary.
    """
    assert 0 <= h < r and all(i < r for i in last_reads(program))
    mass = exact(program)[0] if h == r-1 else solve(program, F(1, 8))[0]
    return int(sum(mass[q] for q in accepting) < F(1, 2))


def assignments(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def exact(program):
    table = {}
    for x in assignments(sum(1 << i for i in last_reads(program))):
        push(table, run(program, x), 1, x)
    return distribution(table, program[0])


def verify_prefix(prefix, fixed, support, bound):
    free = sum(1 << i for i in last_reads(prefix)) & ~fixed
    total, size = 0, sum(support.values())
    past = 1 << fixed.bit_count()
    for v in assignments(free):
        true = Counter(run(prefix, x | v) for x in assignments(fixed))
        approx = Counter()
        for x, count in support.items():
            assert not x & ~fixed
            approx[run(prefix, x | v)] += count
        total += sum(abs(size*true[q]-past*approx[q]) for q in true.keys() | approx.keys())
    assert F(total, size*past*(1 << free.bit_count())) <= bound


def random_program(w, schedule, rng):
    def row():
        return tuple(rng.randrange(w) for _ in range(w))
    return w, 0, tuple((i, row(), row()) for i in schedule)


def inspect(program, epsilon, stats):
    actual, _ = exact(program)
    mass, words, certificate = solve(program, epsilon, stats)
    error = sum(abs(x-y) for x, y in zip(actual, mass))
    assert error <= certificate <= epsilon
    assert sum(mass) == 1
    assert set(words) == {q for q, p in enumerate(mass) if p}
    assert all(run(program, word) == q for q, word in words.items())
    if actual[-1] >= F(1, 2):
        assert program[0]-1 in words
    return error


def test_all():
    stats = Counter()
    seen = dense = 0
    transitions = tuple(product(range(2), repeat=2))
    choices = tuple(product(transitions, repeat=2))
    for schedule in ((0, 1, 0, 1), (0, 1, 1, 0), (0, 0, 1, 1)):
        for gates in product(choices, repeat=4):
            p = 2, 0, tuple((i, a, b) for i, (a, b) in zip(schedule, gates))
            mass, words, cert = compress(p, 3, stats=stats)
            num = sum(run(p, x) for x in range(4))
            assert 2*abs(mass[1]-F(num, 4)) <= cert
            assert all(run(p, x) == q for q, x in words.items())
            if num >= 2 and cert < 1:
                assert 1 in words
            dense += num >= 2
            seen += 1
        print("Schedule", schedule, "cumulative programs, dense:", seen, dense)


def test_interleavings():
    rng = Random(144)
    checks = Counter()
    approx = compressed = replies = 0
    for k in (2, 3, 4):
        for j in range(45):
            n, w = 3 + j % 4, 2 + j % 3
            schedule = list(range(n))*k
            rng.shuffle(schedule)
            p = random_program(w, schedule, rng)
            cap = (1, 3, 5)[j % 3]
            mass, words, bound = compress(p, cap, F(1, 8), checks, check=True)
            actual = exact(p)[0]
            compressed += sum(abs(u-v) for u, v in zip(mass, actual)) > 0
            assert all(run(p, word) == state for state, word in words.items())
            approx += inspect(p, F(1, 4), checks) > 0
            for h in (n-1, n-2):
                response = reply(p, {w-1}, n, h)
                assert (1 << n)*abs(response-actual[-1]) >= 1 << h
                replies += 1
    print("Verified live distributions, sample runs with nonzero error, replies:",
          checks["verified"], compressed, replies)
    print("Comparisons by multiplicity:",
          sorted((key[1:], n) for key, n in checks.items()
                 if isinstance(key, tuple) and key[0] == "pairs"))
    print("Certified solves with nonzero final error:", approx)


def test_sharpness():
    for d in range(1, 9):
        n = 1 << d
        for sign_mask in (0, 1, 7, 273):
            norm2 = 0
            for v in range(n):
                coord = sum((-1)**((u & v).bit_count() + ((sign_mask >> u) & 1))
                            for u in range(n))
                norm2 += 2*coord*coord
            assert F(norm2, n*(2*n)**2) == F(1, 2*n)
    print("Orthogonal sign choices at 8 powers of two:", 32)


def layered_pairs(n, d):
    """Output OR_i(a_i AND b_i) OR parity(b), in batches of d pairs."""
    # State 2*flag + temporary. Read b, then a, then the b's again.
    # Here we keep the parity as a third bit throughout.
    layers = []

    def step(i, transition):
        layers.append((i, *(tuple(transition(q, x) for q in range(8)) for x in (0, 1))))

    for lo in range(0, n, d):
        for j in range(lo, min(n, lo+d)):
            step(2*j+1, lambda q, x: (q & 6) | x)
            step(2*j, lambda q, x: (q & 6) | ((x & q & 1) << 1))
        for j in range(lo, min(n, lo+d)):
            step(2*j+1, lambda q, x: q ^ (x << 2))
    return 8, 0, tuple(layers)


def test_large():
    n, d = 48, 4
    p = layered_pairs(n, d)
    stats = Counter()
    mass, words, bound = solve(p, F(1, 8), stats)
    prob = 1-mass[0]
    actual = 1-(F(3, 4)**n + F(1, 4)**n)/2
    assert 0 < abs(prob-actual) <= bound/2
    witness = next(word for q, word in words.items() if q)
    assert run(p, witness) > 0
    print("Pair test, bits, layers, largest odd set:",
          2*n, len(p[2]), stats["max_odd"])
    print("Estimated acceptance, certified l1 upper bound:", prob, bound)


def test_word_span():
    """Small field version with two previous messages and two-bit labels."""
    def mul(x, y):  # binary polynomials modulo X^4 + X + 1
        value = 0
        while y:
            if y & 1:
                value ^= x
            x = (x << 1) ^ (19 if x & 8 else 0)
            y >>= 1
        return value

    field = range(16)
    grid = range(4)
    inverses = {x: next(y for y in field if mul(x, y) == 1) for x in field if x}

    def interpolate(message, z):
        value = 0
        for i in grid:
            term = (message >> i) & 1
            for j in grid:
                if i != j:
                    term = mul(term, mul(z ^ j, inverses[i ^ j]))
            value ^= term
        return value

    labels = [[mul(interpolate(m, z), b) & 3 for z in field for b in field]
              for m in field]
    triples = checks = largest = 0
    for first, second, current in product(field, repeat=3):
        # The three high bits are the first word. The fourth bit is free.
        u, v, w = first >> 1, second >> 1, current >> 1
        if w in (0, u, v, u ^ v):
            continue
        triples += 1
        counts = [0]*64
        for i, j, k in zip(labels[first], labels[second], labels[current]):
            counts[16*i + 4*j + k] += 1
        for stride in (1, 2, 4, 8, 16, 32):
            for i in range(64):
                if not i & stride:
                    a, b = counts[i], counts[i+stride]
                    counts[i], counts[i+stride] = a+b, a-b
        for mask, coefficient in enumerate(counts):
            if mask & 3:
                assert coefficient in (0, 16, 32, 48)
                checks += 1
                largest = max(largest, coefficient)
    print("Outside-span triples, character bounds, largest bias:",
          triples, checks, F(largest, 256))


def test_first_word():
    """Exact analogue of the common-prefix example with 8-bit messages."""
    common, free = 9, 4
    chosen = [common << free | j for j in range(1 << free)]
    # A row accepts exactly the bit from the indicated linear form.
    # Gaps are measured as twice the surplus over the uniform bit.
    twice = []
    for y in range(256):
        gaps = []
        for target in chosen:
            signed = sum(1 if ((target ^ y) & z).bit_count() % 2 == 0 else -1
                         for z in range(256))
            assert signed == 256*(y == target)
            gaps.append(F(signed, 256))
        twice.append(gaps)
    assert max(max(row) for row in twice) == 1
    assert max(sum(row)/len(row) for row in twice) == F(1, 16)
    # Weight is squared gap / (4*2). All positive messages share word 9.
    total = sum(v*v for row in twice for v in row)/(32*len(chosen))
    assert total == F(1, 32)
    print("Shared first word, unfiltered mass, largest absolute mean bias:",
          common, total, F(1, 32))


if __name__ == "__main__":
    test_sharpness()
    test_first_word()
    test_word_span()
    test_interleavings()
    test_large()
    test_all()
