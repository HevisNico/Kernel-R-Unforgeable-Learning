"""Finite checks for Two reference runs and adaptive queries.

Use Python 3.10 or later with assertions enabled. All probabilities in
the tests are exact. Examples here do not prove the asymptotic bounds.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from random import Random

if not __debug__:
    raise SystemExit("Enable assertions by running without -O and -OO.")


def bit(x, j):
    return (x >> j) & 1


def mask(positions):
    return sum(1 << j for j in positions)


def indices(x):
    return [j for j in range(x.bit_length()) if bit(x, j)]


def submasks(v):
    u = v
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & v


def ordered_paths(x, v, a):
    """The two paths start at x and flip complementary parts of v."""
    for subset in (a, v ^ a):
        z = x
        for k in indices(subset):
            yield z, k
            z ^= 1 << k


N = 6
INPUTS = range(1 << N)
BLOCKS = range(3)


def run(x):
    state = 0
    trace = []
    for i in BLOCKS:
        entry = state
        queries = []
        for t in range(3):
            j = (state + 2*t + 3*i) % N
            queries.append(j)
            if t < 2 or state % 2:
                state = (state + 1 + (t+1)*bit(x, j)) % 4
        trace.append((entry, tuple(queries), state))
    return trace


RUNS = [run(x) for x in INPUTS]


def certificate(x, i):
    """Minimize over read sets for the actual entry, breaking ties by mask."""
    p, reads, out = RUNS[x][i]
    conflicts = [x ^ y for y in INPUTS
                 if RUNS[y][i][0] == p and RUNS[y][i][2] != out]
    candidates = submasks(mask(set(reads)))
    return min((s for s in candidates if all(s & d for d in conflicts)),
               key=lambda s: (s.bit_count(), s))


CERT = [[certificate(x, i) for i in BLOCKS] for x in INPUTS]


def losses(x, k, v):
    return sum((c & ~d & v & ~(1 << k)).bit_count()
               for c, d in zip(CERT[x], CERT[x ^ (1 << k)]))


def check_certificates():
    saved = sum(len(set(RUNS[x][i][1])) - CERT[x][i].bit_count()
                for x in INPUTS for i in BLOCKS)
    assert saved > 0
    checked = missing = rejected = changed = 0
    for pool in (0b111111, 0b110101, 0b101110):
        size = pool.bit_count()
        d = sum(losses(x, k, pool) for k in indices(pool) for x in INPUTS)
        for m in (1, 2, 3):
            edge_losses = 0
            for v_tuple in combinations(indices(pool), m):
                v = mask(v_tuple)
                for x in INPUTS:
                    face = [x ^ u for u in submasks(v)]
                    for a in submasks(v):
                        checked += 1
                        y, z = x ^ a, x ^ a ^ v
                        edge_count = sum(losses(t, k, v)
                                         for t, k in ordered_paths(x, v, a))
                        edge_losses += edge_count
                        lists = [(CERT[y][i] | CERT[z][i]) & v for i in BLOCKS]
                        lost = sum((CERT[x][i] & v & ~lists[i]).bit_count()
                                   for i in BLOCKS)
                        assert lost <= edge_count
                        missing += lost > 0
                        changed += any(CERT[x][i] & v & ~CERT[y][i]
                                       for i in BLOCKS) and not lost
                        if any((CERT[t][i] & v).bit_count() > 1
                               for t in (y, z) for i in BLOCKS):
                            continue

                        # Recover each exit using only exposed and listed bits.
                        state = 0
                        for i, available in enumerate(lists):
                            assert state == RUNS[x][i][0]
                            exits = {RUNS[t][i][2] for t in face
                                     if RUNS[t][i][0] == state
                                     and not (x ^ t) & available}
                            assert RUNS[x][i][2] in exits
                            if len(exits) != 1:
                                assert lost
                                rejected += 1
                                break
                            state = exits.pop()
                        else:
                            assert state == RUNS[x][-1][-1]
            expected = d * comb(size-2, m-2) * (1 << m) if m >= 2 else 0
            assert edge_losses == expected
    assert min(missing, rejected, changed) > 0
    print(f"Certificates saved {saved} positions over all run segments")
    print(f"Checked {checked} pairs of paths, {missing} with losses and {rejected} rejections")
    print(f"The second reference restored all missing positions in {changed} cases")


def reduce_word(word, v):
    out = []
    for j in word:
        if bit(v, j) and (not out or out[-1] != j):
            out.append(j)
    return tuple(out)


def fits(word, schedule):
    letters = iter(schedule)
    return all(j in letters for j in word)


@lru_cache(maxsize=None)
def edits(left, right):
    """Return insertion/deletion distance and letters deleted from the left."""
    if not left:
        return len(right), ()
    if not right:
        return len(left), left
    if left[0] == right[0]:
        return edits(left[1:], right[1:])
    a, dropped = edits(left[1:], right)
    b, kept = edits(left, right[1:])
    if a <= b:
        return a + 1, (left[0],) + dropped
    return b + 1, kept


def check_words():
    words = []
    for x in INPUTS:
        trace = tuple(j for _, reads, _ in RUNS[x] for j in reads)
        words.append((x % N,) + trace + ((x >> 2) % N,) * (x % 3))
    diff = {(x, k): edits(words[x], words[x ^ (1 << k)])
            for x in INPUTS for k in range(N)}
    d = sum(cost for cost, _ in diff.values())
    total_length = sum(map(len, words))
    checked = failed = certified = 0
    for width in (1, 2, 4, 8):
        for m in (1, 2, 3):
            total = risk = lengths = 0
            for live in combinations(range(N), m):
                v = mask(live)
                for x in INPUTS:
                    actual = tuple(j for _, reads, _ in RUNS[x] for j in reads)
                    target = reduce_word(actual, v)
                    crowded = any(len(set(words[x][i:i+width]) & set(live)) > 1
                                  for i in range(0, len(words[x]), width))
                    for a in submasks(v):
                        refs = [words[x ^ a], words[x ^ a ^ v]]
                        schedule = []
                        for i in range(0, max(map(len, refs)) + width, width):
                            for word in refs:
                                window = word[max(0, i-width):i+2*width]
                                schedule.extend(j for j in window if bit(v, j))
                        lengths += len(schedule)
                        cost = 0
                        deleted = False
                        for edge in ordered_paths(x, v, a):
                            change, drops = diff[edge]
                            cost += change
                            deleted |= any(j != edge[1] and bit(v, j) for j in drops)
                        accept = fits(target, schedule)
                        safe = not (crowded or deleted or cost > width)
                        assert not safe or accept
                        certified += safe
                        total += 1
                        risk += not accept
            theta = Fraction(m*(m-1), N*(N-1))
            rhs = theta*d + Fraction(m*d, N*width) + theta*width*total_length
            assert risk * len(INPUTS) <= rhs * total
            assert lengths * len(INPUTS) * N <= total * 6 * m * total_length
            failed += risk
            checked += total
    assert certified and failed
    print(f"Checked {checked} order embeddings, {certified} guaranteed and {failed} failed")
    print("Every failed embedding had an exceptional event")


def check_selection():
    inc = [({0, 1}, {2, 3}), ({1}, {2, 4}), ({4, 5}, {0, 3}),
           ({2}, {1, 5}), ({0, 4}, {1, 3})]
    tested = 0
    for p in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1)):
        weights = (1-p, p/2, p/2)
        good = Counter()
        for choices in product(range(3), repeat=len(inc)):
            probability = prod(weights[c] for c in choices)
            for j in range(N):
                frozen = sum(c == 0 and j in data
                             for (ctrl, data), c in zip(inc, choices))
                active = sum(c == 2 and j in ctrl | data
                             for (ctrl, data), c in zip(inc, choices))
                exposed = any((j in ctrl and c != 2) or (j in data and c == 1)
                              for (ctrl, data), c in zip(inc, choices))
                sufficient = all((j not in ctrl or c == 2) and (j not in data or c == 0)
                                 for (ctrl, data), c in zip(inc, choices))
                if sufficient:
                    assert not exposed
                    assert active == sum(j in ctrl for ctrl, _ in inc)
                    assert frozen == sum(j in data for _, data in inc)
                    good[j] += probability
                tested += 1
        for j in range(N):
            a = sum(j in ctrl for ctrl, _ in inc)
            d = sum(j in data for _, data in inc)
            assert good[j] == (p/2)**a * (1-p)**d
    print(f"Checked {tested} selections and coordinates with exact rational probabilities")


def check_lookup():
    rng = Random(97201)
    n, w, passes, fanout = 10, 3, 5, 3
    programs = []
    for _ in range(passes):
        permutation = rng.sample(range(n), n)
        programs.append([
            (j, rng.randrange(1 << w),
             [[rng.randrange(n) for _ in range(1 << w)] for _ in range(fanout)])
            for j in permutation
        ])
    values = []
    checked = 0
    for x in range(1 << n):
        value = 0
        for program in programs:
            z = 0
            for t in range(0, n, 2):
                block = program[t:t+2]
                controls = {item[0] for item in block}
                counts = Counter()
                for j, v, table in block:
                    if bit(x, j):
                        z ^= v
                    for row in table:
                        counts[row[z]] += 1

                def effect(y):
                    return sum(bit(y, j) * c for j, c in counts.items()) % 2

                value ^= effect(x)
                for j in set(counts) - controls:
                    assert (effect(x) ^ effect(x ^ (1 << j))) == counts[j] % 2
                    checked += 1
        values.append(value)

    # Convert the full truth table to algebraic normal form.
    for j in range(n):
        for x in range(1 << n):
            if bit(x, j):
                values[x] ^= values[x ^ (1 << j)]
    degree = max(x.bit_count() for x, value in enumerate(values) if value)
    assert degree <= w + 1
    print(f"Checked {checked} lookup effects and obtained Boolean degree {degree} at width {w} bits")


def check_feedback():
    length = 6
    runs = 0
    resets = Counter()
    for maps in product(range(4), repeat=length):
        beta = [bit(t, 0) for t in maps]
        alpha = [bit(t, 0) ^ bit(t, 1) for t in maps]
        for initial in (0, 1):
            z = initial
            for t in maps:
                z = bit(t, z)
            last = max((i for i, a in enumerate(alpha) if not a), default=-1)
            resets[last] += 1
            cases = []
            if all(alpha):
                cases.append(initial ^ (sum(beta) % 2))
            for r in range(length):
                if not alpha[r] and all(alpha[r+1:]):
                    cases.append(sum(beta[r:]) % 2)
            assert cases == [z]
            runs += 1
    assert len(resets) == length + 1

    # A polynomial is a set of monomial masks. Addition is symmetric difference.
    rng = Random(197)
    deg = 2
    inputs = range(1 << 5)
    monomials = [m for m in inputs if m.bit_count() <= deg]
    pairs = [[set(rng.sample(monomials, 6)) for _ in range(2)] for _ in range(length)]
    alpha = [p ^ q for p, q in pairs]
    beta = [p for p, _ in pairs]

    def value(poly, x):
        return sum(x & m == m for m in poly) % 2

    checked = 0
    for initial, final in product(range(2), repeat=2):
        terms = Counter()
        for r in range(-1, length):
            equations = [a ^ {0} for a in alpha[r+1:]]
            if r >= 0:
                equations.append(alpha[r])
            bit_test = {0} if final ^ (initial if r == -1 else 0) else set()
            for b in beta[max(0, r):]:
                bit_test ^= b
            equations.append(bit_test)
            weight = Fraction(1, 1 << len(equations))
            for subset in range(1 << len(equations)):
                poly = set()
                for j in indices(subset):
                    poly ^= equations[j]
                assert all(m.bit_count() <= deg for m in poly)
                terms[frozenset(poly)] += weight
        assert sum(terms.values()) == length + 1
        for x in inputs:
            z = initial
            for pair in pairs:
                z = value(pair[z], x)
            reconstructed = sum(c * (-1)**value(poly, x) for poly, c in terms.items())
            assert reconstructed == int(z == final)
            checked += 1
    print(f"Checked {runs} binary feedback runs and {checked} exact phase reconstructions")


def check_backward():
    n = 8
    domain = range(1 << n)
    steps = 12

    def query(t, p):
        return (3*t + p) % n

    def update(t, p, reply):
        return ((p+1)*(t+1) + reply*(p+2)) % 5

    def parity(x):
        return x.bit_count() & 1

    def execute(x):
        path = [0]
        for t in range(steps):
            p = path[-1]
            path.append(update(t, p, bit(x, query(t, p))))
        return path

    paths = [execute(x) for x in domain]
    target = [int(path[-1] in (0, 2)) for path in paths]
    counts = Counter()

    def visit(t, cell, offset, labels, equations):
        counts["cells"] += 1
        assert all(labels[paths[x][t]] ^ offset[0] ^ parity(x & offset[1]) == target[x]
                   for x in cell)

        # Vertex n has fixed value zero. Every other component is free.
        components = [{i} for i in range(n+1)]
        for row, rhs in equations:
            assert row.bit_count() <= 2 and all(parity(x & row) == rhs for x in cell)
            if row:
                a, b = (indices(row) + [n])[:2]
                left = next(c for c in components if a in c)
                right = next(c for c in components if b in c)
                if left != right:
                    left.update(right)
                    components.remove(right)
        assert len(cell) == 1 << (len(components)-1)
        for group in components:
            if n not in group:
                assert {x ^ mask(group) for x in cell} == set(cell)
        if not t:
            counts["leaves"] += 1
            counts["covered"] += len(cell)
            return

        t -= 1
        states = sorted({paths[x][t] for x in cell})
        functions = {}
        for p in states:
            lo, hi = (labels.get(update(t, p, b), 0) for b in (0, 1))
            functions[p] = lo, (1 << query(t, p)) if lo != hi else 0
        h, a = functions[states[0]]
        groups = {}
        for x in cell:
            key = tuple(h ^ lo ^ parity(x & (a ^ row)) for lo, row in functions.values())
            groups.setdefault(key, []).append(x)
        for key, subcell in groups.items():
            more = [(a ^ row, h ^ lo ^ answer)
                    for (lo, row), answer in zip(functions.values(), key)]
            counts["pairs"] += sum(row.bit_count() == 2 for row, _ in more)
            counts["fixed"] += sum(row.bit_count() == 1 for row, _ in more)
            visit(t, subcell, (h ^ offset[0], a ^ offset[1]),
                  dict(zip(states, key)), equations + more)

    visit(steps, list(domain), (0, 0), {i: int(i in (0, 2)) for i in range(5)}, [])
    assert counts["covered"] == len(domain)
    assert counts["pairs"] and counts["fixed"] and counts["leaves"] > 1
    print(f"Verified the backward invariant in {counts['cells']} cells and "
          f"{counts['leaves']} final cells covering {counts['covered']} inputs")


if __name__ == "__main__":
    check_certificates()
    check_words()
    check_selection()
    check_lookup()
    check_feedback()
    check_backward()
    print("All finite checks passed.")
