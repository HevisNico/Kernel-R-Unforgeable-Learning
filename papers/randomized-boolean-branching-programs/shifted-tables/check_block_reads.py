"""Blockwise additive counting for oblivious branching programs.

The finite checks use the schedule version of the theorem. A block stores
one ordering of its distinct variables and a possibly much longer sequence
of actual tests. No tensor packages or floating point operations are used.
Python 3.10+ and check_last_reads.py from the preceding note.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil
from random import Random

from check_last_reads import assignments, upper_root


@dataclass(frozen=True)
class Block:
    order: tuple
    enter: tuple
    layers: tuple

    def apply(self, state, word):
        state = self.enter[state]
        for x, left, right in self.layers:
            state = (right if word >> x & 1 else left)[state]
        return state


@dataclass(frozen=True)
class Table:
    order: tuple
    values: tuple

    def apply(self, state, word):
        idx = sum(((word >> x) & 1) << j for j, x in enumerate(self.order))
        return self.values[idx][state]


def rank_bound(part, w, pos):
    if isinstance(part, Table):
        return w << min(pos+1, len(part.order)-1-pos)
    if pos+1 == len(part.order):
        return w
    return w**(cut(part, set(part.order[:pos+1]))+2)


def block(w, layers, order=None):
    if order is None:
        order = tuple(dict.fromkeys(x for x, a, b in layers))
    assert set(order) == {x for x, a, b in layers} and len(order) == len(set(order))
    return Block(tuple(order), tuple(range(w)), tuple(layers))


def run(p, word):
    w, q, blocks = p
    for part in blocks:
        q = part.apply(q, word)
    return q


def incidence(p):
    return Counter(x for part in p[2] for x in part.order)


def depth(p):
    return max(incidence(p).values(), default=0)


def cut(part, prefix):
    """Number of adjacent transitions on opposite sides."""
    flags = [x in prefix for x, a, b in part.layers]
    return sum(a != b for a, b in zip(flags, flags[1:]))


def crossings(part):
    return max(cut(part, set(part.order[:j])) for j in range(len(part.order)+1))


def compose(a, b):
    return tuple(b[i] for i in a)


def specialize(part, mask, word, names):
    if isinstance(part, Table):
        live = [i for i in part.order if not mask >> i & 1]
        rows = []
        for y in range(1 << len(live)):
            z = word | sum(((y >> i) & 1) << bit for i, bit in enumerate(live))
            idx = sum(((z >> bit) & 1) << j for j, bit in enumerate(part.order))
            rows.append(part.values[idx])
        return Table(tuple(names.get(x, x) for x in live), tuple(rows))
    # Fixed steps get composed into the preceding step or the entry map.
    enter, layers = part.enter, []
    for i, a, b in part.layers:
        if mask >> i & 1:
            edge = b if word >> i & 1 else a
            if layers:
                j, x, y = layers[-1]
                layers[-1] = (j, compose(x, edge), compose(y, edge))
            else:
                enter = compose(enter, edge)
        else:
            layers.append((names.get(i, i), a, b))
    return Block(tuple(names.get(x, x) for x in part.order if not mask >> x & 1),
                 enter, tuple(layers))


def joint(left, right):
    if isinstance(left, Table):
        assert left.order == right.order
        w = len(left.values[0])
        return Table(left.order, tuple(tuple(w*x+y for x in a for y in b)
                                       for a, b in zip(left.values, right.values)))
    w = len(left.enter)

    def pair(a, b):
        return tuple(w*x+y for x in a for y in b)

    layers = []
    assert left.order == right.order and len(left.layers) == len(right.layers)
    for (i, a, b), (j, c, d) in zip(left.layers, right.layers):
        assert i == j
        layers.append((i, pair(a, c), pair(b, d)))
    return Block(left.order, pair(left.enter, right.enter), tuple(layers))


def comparison(p, j, position, mask, x, y, fresh=True):
    """Rename only the end of the current block's variable order."""
    w, q, blocks = p
    offset = max(incidence(p), default=-1)+1
    suffix = blocks[j].order[position+1:]
    names = {i: i+offset for i in suffix} if fresh else {}
    output = []
    for t, part in enumerate(blocks[:j+1]):
        relabel = names if t == j else {}
        output.append(joint(specialize(part, mask, x, relabel),
                            specialize(part, mask, y, relabel)))
    return w*w, q*w+q, tuple(output)


def collect(hist, key, weight, word):
    if weight:
        if key in hist:
            hist[key][0] += weight
        else:
            hist[key] = [weight, word]


def distribution(w, hist):
    total = sum(v[0] for v in hist.values())
    return (tuple(F(hist.get(i, (0,))[0], total) for i in range(w)),
            {i: v[1] for i, v in hist.items()})


def exact_block(part, start):
    """Contract the path in the chosen variable order, retaining edge states."""
    if isinstance(part, Table):
        hist = {}
        for v, row in enumerate(part.values):
            word = sum(((v >> i) & 1) << x for i, x in enumerate(part.order))
            collect(hist, row[start], 1, word)
        return hist
    w = len(part.enter)
    start = part.enter[start]
    if not part.layers:
        return {start: [1, 0]}
    # Combine adjacent occurrences. Parallel boundary edges are distinct.
    rows = []
    for i, a, b in part.layers:
        if rows and rows[-1][0] == i:
            _, u, v = rows.pop()
            a, b = compose(u, a), compose(v, b)
        rows.append((i, a, b))

    active = set()
    edges, hist = (), {(): [1, 0]}
    for x in part.order:
        active.add(x)
        sites = [t for t, row in enumerate(rows) if row[0] == x]
        # Edge t is just before test t. Keep the final state once exposed.
        keep = [t for t in range(1, len(rows))
                if (rows[t-1][0] in active) != (rows[t][0] in active)]
        if rows[-1][0] in active:
            keep.append(len(rows))
        new = [t for t in sites if t and t not in edges]
        nxt = {}
        for key, (count, word) in hist.items():
            state = dict(zip(edges, key))
            state[0] = start
            for values in product(range(w), repeat=len(new)):
                state.update(zip(new, values))
                for bit in (0, 1):
                    for t in sites:
                        dest = rows[t][1+bit][state[t]]
                        if t+1 in edges and state[t+1] != dest:
                            break
                        state[t+1] = dest
                    else:
                        collect(nxt, tuple(state[e] for e in keep),
                                count, word | (bit << x))
        hist, edges = nxt, tuple(keep)
    assert edges == (len(rows),)
    assert sum(count for count, word in hist.values()) == 1 << len(part.order)
    return {key[0]: data for key, data in hist.items()}


def base(p):
    w, q, blocks = p
    assert depth(p) <= 1
    hist = {q: [1, 0]}
    for part in blocks:
        nxt = {}
        for u, (count, word) in hist.items():
            for v, (mult, extra) in exact_block(part, u).items():
                collect(nxt, v, count*mult, word | extra)
        hist = nxt
    return (*distribution(w, hist), F(0))


def brute(p):
    hist = {}
    for word in assignments(sum(1 << x for x in incidence(p))):
        collect(hist, run(p, word), 1, word)
    return distribution(p[0], hist)


def diagonal(w, mass):
    return sum(mass[q*w+q] for q in range(w))


def check_law(prefix, fixed, support, bound):
    free = sum(1 << i for i in incidence(prefix)) & ~fixed
    size, total = sum(support.values()), F(0)
    for v in assignments(free):
        true = Counter(run(prefix, x | v) for x in assignments(fixed))
        empirical = Counter()
        for x, count in support.items():
            assert not x & ~fixed
            empirical[run(prefix, x | v)] += count
        total += sum(abs(F(true[q], 1 << fixed.bit_count()) - F(empirical[q], size))
                     for q in true.keys() | empirical.keys())
    assert total/(1 << free.bit_count()) <= bound


def compress(p, cap, tau, stats, check=False):
    """Return a distribution, witnesses and a posteriori l1 bound."""
    w, start, blocks = p
    d = depth(p)
    if d <= 1:
        return base(p)
    last = {x: j for j, part in enumerate(blocks) for x in part.order}
    support, fixed, bound = {0: cap}, 0, F(0)
    for j, part in enumerate(blocks):
        for pos, x in enumerate(part.order):
            if last[x] != j:
                continue
            fixed |= 1 << x
            cache = {}

            def gram(u, v):
                if u == v:
                    return F(1)
                key = min(u, v), max(u, v)
                if key not in cache:
                    pair = comparison(p, j, pos, fixed, u, v)
                    assert depth(pair) < d
                    stats["pair", d, depth(pair)] += 1
                    mass, _, cert = solve(pair, tau, stats)
                    g = diagonal(w, mass)
                    assert cert <= tau
                    if check:
                        assert abs(g-diagonal(w, brute(pair)[0])) <= tau
                        # Independently enumerate old live bits and new suffix.
                        prefix = w, start, blocks[:j]
                        live = sum(1 << i for i in incidence((w, start, blocks[:j+1]))) & ~fixed
                        end = sum(1 << i for i in part.order[pos+1:])
                        hits = 0
                        for z in assignments(live):
                            a, b = run(prefix, u | z), run(prefix, v | z)
                            for y in assignments(end):
                                h = (z & ~end) | y
                                hits += part.apply(a, u | h) == part.apply(b, v | h)
                        exact = F(hits, 1 << (live.bit_count()+end.bit_count()))
                        assert abs(g-exact) <= tau
                        stats["checked_gram"] += 1
                    cache[key] = g
                return cache[key]

            new, signed, odd = Counter(), Counter(), []
            for word, count in sorted(support.items()):
                other = word | (1 << x)
                if count >= 2:
                    new[word] += count//2
                    new[other] += count//2
                if count & 1:
                    odd.append((word, other))
            h = len(odd)
            square = F(0)
            for u, v in odd:
                score = sum(c*(gram(u, t)-gram(v, t)) for t, c in signed.items() if c)
                sign = 1 if score <= 0 else -1
                square += 2*(1-gram(u, v)) + 2*sign*score
                signed[u] += sign
                signed[v] -= sign
                new[u if sign == 1 else v] += 1
            rho = F(0) if d == 2 else tau
            upper = min(2*h+4*rho*h*(h-1), square+2*rho*h+4*rho*h*(h-1))
            assert upper >= 0
            rank = rank_bound(part, w, pos)
            bound += upper_root(F(w*rank, 4*cap*cap)*upper)
            support = new
            assert sum(new.values()) == cap
            if check:
                check_law((w, start, blocks[:j+1]), fixed, support, bound)
                stats["checked_cut"] += 1

    hist = {}
    for word, count in support.items():
        collect(hist, run(p, word), count, word)
    return (*distribution(w, hist), bound)


def solve(p, eps=F(1, 4), stats=None):
    """Adaptive cap, with an analytic fallback. Slow for large ranks."""
    if stats is None:
        stats = Counter()
    eps = F(eps)
    assert 0 < eps <= 1
    d = depth(p)
    if d <= 1:
        return base(p)
    w, n = p[0], len(incidence(p))
    rank = max(rank_bound(b, w, j) for b in p[2] for j in range(len(b.order)))
    limit = ceil(4*w*rank*n*n/(eps*eps))
    tau = eps*eps/(8*w*rank*n*n)
    cap = 1
    while True:
        mass, words, error = compress(p, cap, tau, stats)
        if error <= eps:
            return mass, words, error
        if cap == limit:
            return mass, words, eps/2
        cap = min(cap*2, limit)


def random_block(w, schedule, order, rng):
    def row():
        return tuple(rng.randrange(w) for _ in range(w))
    return block(w, [(x, row(), row()) for x in schedule], order)


def compare_fresh():
    # The first block sets the state to b AND z, the second toggles by b AND z.
    def make(toggle):
        edges = []
        for i in range(2):
            def step(q, x):
                if i == 0:
                    return (q & 2) | x
                return ((q & 2) if toggle else 0) ^ ((x & q & 1) << 1)
            edges.append((i, *(tuple(step(q, bit) for q in range(4)) for bit in (0, 1))))
        return block(4, edges)
    p = 4, 0, (make(False), make(True))
    a = comparison(p, 1, 0, 1, 0, 1, fresh=True)
    b = comparison(p, 1, 0, 1, 0, 1, fresh=False)
    assert (depth(a), depth(b)) == (1, 2)
    assert diagonal(4, base(a)[0]) == F(1, 2)
    assert diagonal(4, brute(b)[0]) == 1
    print("Fresh and reused suffix, agreement and block incidence:",
          F(1, 2), depth(a), 1, depth(b))


def small_tests():
    rng = Random(765)
    stats = Counter()
    checked, rounded = 0, 0
    for _ in range(140):
        n = rng.randrange(2, 7)
        w = rng.randrange(2, 4)
        order = list(range(n))
        seq = order*(1+rng.randrange(3))
        rng.shuffle(seq)
        rng.shuffle(order)
        b = random_block(w, seq, order, rng)
        for q in range(w):
            p = w, q, (b,)
            mass, words, _ = base(p)
            assert mass == brute(p)[0]
            assert all(run(p, v) == t for t, v in words.items())
            checked += 1
    print("One-block contractions including all start states:", checked)
    schedules = (
        (((0, 1, 0), (1, 0)), ((1, 0, 2, 1, 2, 0), (0, 1, 2))),
        (((0, 1, 0, 1), (0, 1)), ((1, 2, 1, 2), (1, 2)),
         ((2, 3, 2, 3), (3, 2))),
        (((0, 1, 0), (1, 0)), ((0, 1, 2, 0), (0, 2, 1)),
         ((0, 1, 2, 2), (0, 2, 1))),
    )
    for test, schedule in enumerate(schedules):
        for j in range(10):
            w = 2
            blocks = tuple(random_block(w, seq, order, rng) for seq, order in schedule)
            p = w, 0, blocks
            mass, words, cert = compress(p, 1+2*(j % 2), F(1, 8), stats, True)
            truth = brute(p)[0]
            err = sum(abs(a-b) for a, b in zip(mass, truth))
            assert err <= cert
            rounded += (err > 0)
            assert all(run(p, x) == q for q, x in words.items())
            mass, words, cert = solve(p, F(1, 4), stats)
            assert sum(abs(a-b) for a, b in zip(mass, truth)) <= cert <= F(1, 4)
            assert all(run(p, x) == q for q, x in words.items())
            if truth[1] >= F(1, 2):
                assert 1 in words
    print("Conditional laws, independent Gram checks, nonzero errors:",
          stats["checked_cut"], stats["checked_gram"], rounded)
    print("Comparison calls:", sorted((key[1:], n) for key, n in stats.items()
                                      if isinstance(key, tuple)))


def grid_program(side):
    """Two sweeps per row, then two per column. Flag forbidden equal pairs."""
    def scan(vertical):
        layers, order = [], []
        for line in range(side):
            indices = [line + side*j if vertical else side*line + j for j in range(side)]
            order.extend(indices)
            for color in (0, 1):
                walk = indices[::-1] if color else indices
                for visit, cell in enumerate(walk):
                    i = side-1-visit if color else visit

                    def step(q, bit):
                        if q & 2:
                            return 2
                        edge_index = i if color else i-1
                        if visit and edge_index % 2 == color and (q & 1) == bit == color:
                            return 2
                        return 0 if visit == side-1 else bit

                    layers.append((cell, *(tuple(step(q, bit) for q in range(4))
                                            for bit in (0, 1))))
        return block(4, layers, order)
    return 4, 0, (scan(False), scan(True))


def repeated_grid(n):
    # Compile a scan for every forbidden row word. Each scan compares
    # every cell, accumulating failures in a sticky flag (state 2).
    bad = [x for x in range(1 << n)
           if any((x >> i) & 3 == (3 if i % 2 else 0) for i in range(n-1))]
    layers = []
    for target in bad:
        for i in range(n):
            def step(q, bit):
                if q & 2:
                    return 2
                mismatch = (i != 0 and q == 1) or bit != ((target >> i) & 1)
                if i == n-1:
                    return 0 if mismatch else 2
                return int(mismatch)
            layers.append((i, *(tuple(step(q, b) for q in range(4)) for b in range(2))))
    part = block(4, layers)
    values = tuple(tuple(part.apply(q, word) for q in range(4)) for word in range(1 << n))
    for word, row in enumerate(values):
        assert row[0] == row[1] == 2*int(word in bad)
        assert row[2:] == (2, 2)
    order = [tuple(i*n+j for j in range(n)) for i in range(n)]
    order += [tuple(i*n+j for i in range(n)) for j in range(n)]
    return (4, 0, tuple(Table(t, values) for t in order)), 2*len(bad)


def valid_grids(n):
    legal = [x for x in range(1 << n)
             if all((x >> i) & 3 != (3 if i % 2 else 0) for i in range(n-1))]
    counts = dict.fromkeys(legal, 1)
    for i in range(n-1):
        def ok(x, y):
            return (x & y) == 0 if i % 2 else (x | y) == (1 << n)-1
        counts = {y: sum(v for x, v in counts.items() if ok(x, y)) for y in legal}
    return sum(counts.values())


def test_grid():
    small = grid_program(3)
    assert brute(small)[0][0] == F(valid_grids(3), 1 << 9)
    n = 8
    p = grid_program(n)
    assert max(map(crossings, p[2])) == 3
    stats = Counter()
    mass, words, err = solve(p, F(1, 8), stats)
    prob = F(valid_grids(n), 1 << (n*n))
    assert 0 < 2*abs(prob-mass[0]) <= err <= F(1, 8)
    assert all(run(p, x) == q for q, x in words.items())
    print("Grid side, reads per bit, incidence, crossings:", n, 4, depth(p), 3)
    print("Rejection by row counting, estimate, l1 bound:", prob, mass[0], err)
    p, reads = repeated_grid(n)
    mass, words, err = solve(p, F(1, 8))
    assert 0 < 2*abs(prob-mass[0]) <= err <= F(1, 8)
    assert all(run(p, x) == q for q, x in words.items())
    print("Table version, reads per bit, incidence, rejection, l1 bound:",
          reads, depth(p), mass[0], err)


@lru_cache(maxsize=None)
def order_at_cost(seq, c):
    """Enumerate sets whose indicator along seq has at most c changes."""
    path = {frozenset(): ()}
    allowed = set()
    for j in range(min(c+1, len(seq))):
        for edges in combinations(range(1, len(seq)), j):
            sides = [set(), set()]
            flag = 0
            for i, x in enumerate(seq):
                flag ^= i in edges
                sides[flag].add(x)
            if sides[0].isdisjoint(sides[1]):
                allowed.update(map(frozenset, sides))
    for group in sorted(allowed, key=lambda a: (len(a), sorted(a))):
        for v in sorted(group):
            prev = group - {v}
            if prev in path:
                path[group] = path[prev] + (v,)
                break
    return path.get(frozenset(seq))


def greedy(seq, c):
    groups = []
    start = 0
    while start < len(seq):
        end = start+1
        while end < len(seq) and order_at_cost(seq[start:end+1], c) is not None:
            end += 1
        groups.append((start, end))
        start = end
    return groups


def test_partitions():
    words = checked = tight = 0
    for seq in product(range(3), repeat=6):
        for c in (1, 2):
            words += 1
            g = greedy(seq, c)
            for i, j in g:
                order = order_at_cost(seq[i:j], c)
                part = block(2, [(x, (0, 1), (1, 0)) for x in seq[i:j]], order)
                assert crossings(part) <= c
            count = Counter(x for i, j in g for x in set(seq[i:j]))
            for bits in range(32):
                ends = [0] + [i for i in range(1, 6) if bits >> (i-1) & 1] + [6]
                ranges = list(zip(ends, ends[1:]))
                if any(order_at_cost(seq[i:j], c) is None for i, j in ranges):
                    continue
                other = Counter(x for i, j in ranges for x in set(seq[i:j]))
                assert all(count[x] <= 2*other[x] for x in count)
                assert all(sum(a < j and b > i for a, b in g) <= 2 for i, j in ranges)
                tight += any(count[x] == 2*other[x] for x in count)
                checked += 1
    print("Schedule-budget pairs, feasible partitions, equality cases:",
          words, checked, tight)


def adaptive_check(n, cap):
    """Greedy compression at adaptive nodes, exact comparisons in one block."""
    size = 1 << n
    total_bits = n+2*size
    start = (0, 0, 0)  # shift, parity, temporary
    prefix = 2, 0, (block(2, [(n+i, (0, 1), (1, 1)) for i in range(size)]),)

    def visit(t, node, b):
        s, a, tmp = node
        if t < n:
            return t, (s | (b << t), a, tmp)
        j = (t-n)//2
        if (t-n) % 2:
            return n+size+(j ^ s), (s, a ^ (tmp & b), 0)
        return n+j, (s, a, b)

    def terminal(word):
        u = start
        for t in range(total_bits):
            i, _ = visit(t, u, 0)
            _, u = visit(t, u, (word >> i) & 1)
        return u[1] ^ run(prefix, word)

    @lru_cache(maxsize=None)
    def feature(mask, word):
        return specialize(prefix[2][0], mask, word, {})

    @lru_cache(maxsize=None)
    def agree(a, b):
        return diagonal(2, base((4, 0, (joint(a, b),)))[0])

    law = {start: (0, Counter({0: F(1)}))}
    err, merges = F(0), 0
    for t in range(total_bits):
        children = {}
        for u, (mask, hist) in law.items():
            for b in (0, 1):
                i, child = visit(t, u, b)
                assert not mask >> i & 1
                fixed = mask | 1 << i
                common, weights = children.setdefault(child, (fixed, Counter()))
                assert fixed == common
                for word, weight in hist.items():
                    weights[word | (b << i)] += weight/2
        law = {}
        for u, (mask, hist) in children.items():
            prob = sum(hist.values())
            if len(hist) <= cap:
                law[u] = mask, hist
                continue
            merges += 1
            choices = list(hist)
            vec = [feature(mask, x) for x in choices]
            matrix = [[agree(a, b) for b in vec] for a in vec]
            mean = [sum(x*hist[w]/prob for x, w in zip(row, choices)) for row in matrix]
            delta = [F(0)]*len(vec)
            out = Counter()
            for step in range(cap):
                idx = min(range(len(vec)), key=delta.__getitem__)
                out[choices[idx]] += prob/cap
                delta = [x+g-m for x, g, m in zip(delta, matrix[idx], mean)]
            sq = sum(delta[i]*(out[x]-hist[x])/(prob*cap) for i, x in enumerate(choices))
            assert 0 <= sq <= F(2, cap)
            err += prob*upper_root(2*sq)
            law[u] = mask, out
    estimate = sum(p*(u[1] ^ run(prefix, word))
                   for u, (mask, hist) in law.items() for word, p in hist.items())
    truth = F(sum(terminal(v) for v in range(1 << total_bits)), 1 << total_bits)
    assert 2*abs(estimate-truth) <= err
    assert all(terminal(v) == (u[1] ^ run(prefix, v))
               for u, (_, hist) in law.items() for v in hist)
    return merges, estimate, truth


def test_adaptive():
    cases = [adaptive_check(n, m) for n in (1, 2) for m in (1, 3, 5, 8)]
    print("Adaptive trials, compressions, nonzero errors:",
          len(cases), sum(v[0] for v in cases), sum(a != b for _, a, b in cases))


def test_replay():
    # Four transformations of three states. A controller chooses a stored
    # table depending on a fresh bit and the state reached so far.
    w, rng = 3, Random(917)
    pool = [random_block(w, (i, i+1, i, i+1), (i, i+1), rng) for i in range(4)]
    pairs = count = 0
    for word in range(32):
        tables = [tuple(b.apply(q, word) for q in range(w)) for b in pool]
        pairs += sum(compose(a, b) != compose(b, a) for a, b in combinations(tables, 2))
        for control in range(256):
            direct = replay = 0
            for j in range(8):
                idx = (j + (control >> j & 1) + direct) % 4
                direct = pool[idx].apply(direct, word)
                idx2 = (j + (control >> j & 1) + replay) % 4
                replay = tables[idx2][replay]
                assert direct == replay
            count += 1
    assert pairs > 0
    print("Noncommuting table pairs, verified executions:", pairs, count)


def test_grid_rank():
    # The crossing matrix over F_2 controls the real rank of the sign matrix.
    n = 4
    vertices = range(n*n)
    adjacency = []
    for a in vertices:
        i, j = divmod(a, n)
        adjacency.append(sum(1 << b for b in vertices
                             if abs(i-b//n)+abs(j-b % n) == 1))
    ranks = Counter()
    for subset in combinations(vertices, len(vertices)//2):
        mask = sum(1 << a for a in subset)
        basis = {}
        for a in subset:
            row = adjacency[a] & ~mask
            while row:
                pivot = row.bit_length()-1
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
        ranks[len(basis)] += 1
    assert min(ranks) >= 1
    print("Balanced 4 by 4 grid cuts by binary crossing rank:", sorted(ranks.items()))


if __name__ == "__main__":
    compare_fresh()
    small_tests()
    test_partitions()
    test_adaptive()
    test_grid()
    test_grid_rank()
    test_replay()
