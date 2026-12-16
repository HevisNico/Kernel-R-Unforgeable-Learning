"""Finite checks for Auditing the mixing of training orders.

Use Python >= 3.10 with assertions enabled. No external modules are needed.
These tests do not check an asymptotic code theorem or a mixing exponent.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from fractions import Fraction
from math import factorial
from random import Random


def compile_data(n, q, factors):
    """Factors are pairs (scope, tuple of allowed assignments)."""
    groups = [[] for _ in range(n + len(factors))]
    inc = [[i for i, (scope, _) in enumerate(factors) if v in scope] for v in range(n)]
    slots, features = [], {}

    def add(group, value, cells):
        support = cells + [('marker', group, j) for j in range(4-len(cells))]
        assert len(set(support)) == len(support) == 4
        mask = sum(1 << features.setdefault(f, len(features)) for f in support)
        groups[group].append(len(slots))
        slots.append((group, value, mask))

    for v in range(n):
        for c in range(q):
            add(v, c, [(v, i, c) for i in inc[v]])
    for i, (scope, allowed) in enumerate(factors):
        for word in allowed:
            add(n+i, word, [(v, i, c) for v, a in zip(scope, word)
                            for c in range(q) if c != a])
    assert len(set(x[2] for x in slots)) == len(slots)
    assert len(features) == 4*len(groups)
    return groups, slots, features


def execute(slots, order):
    w = 0
    history = [0]
    accepted = []
    for j in order:
        x = slots[j][2]
        if x & w == 0:
            w |= x
            accepted.append(j)
        history.append(w)
    return tuple(history), frozenset(accepted)


def scores(slots, order, history):
    return tuple(tuple((slots[j][2] & state).bit_count() for state in history)
                 for j in order)


def greedy_test():
    factors = [((0, 1), ((0, 0), (1, 1)))]
    groups, slots, features = compile_data(2, 2, factors)
    target = (1 << len(features))-1
    orbits = {}
    by_trace = defaultdict(Counter)
    successful = {}
    all_orders = list(permutations(range(6)))
    for order in all_orders:
        history, chosen = execute(slots, order)
        translated = tuple(j ^ 1 for j in order)
        new, other = execute(slots, translated)
        g = tuple(slots[j][0] for j in order)
        gram = tuple((slots[i][2] & slots[j][2]).bit_count() for i in order for j in order)
        assert orbits.setdefault((g, gram), min(order, translated)) == min(order, translated)
        assert scores(slots, order, history) == scores(slots, translated, new)
        assert {j ^ 1 for j in chosen} == other
        assert history[-1].bit_count() == new[-1].bit_count()
        if history[-1] != target:
            continue
        x = tuple(slots[next(iter(set(g) & chosen))][1] for g in groups)
        assert x[0] == x[1] and x[2] == x[:2]
        successful[order] = x[0]
        trace = tuple(slots[j][0] for j in order), scores(slots, order, history)
        by_trace[trace][x[0]] += 1
    assert len(orbits) == 360
    assert successful[0, 1, 5, 4, 2, 3] == 0 and successful[1, 0, 5, 4, 2, 3] == 1
    assert all(c[0] == c[1] > 0 for c in by_trace.values())
    start = next(iter(successful))
    seen = {start}
    stack = [start]
    cross = 0
    while stack:
        p = stack.pop()
        for i in range(5):
            q = p[:i] + (p[i+1], p[i]) + p[i+2:]
            if q in successful:
                cross += successful[p] != successful[q]
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
    assert len(seen) == len(successful) and cross > 0 and cross % 2 == 0
    print(f"Equality: {len(all_orders)} orders, {len(seen)} exact, "
          f"{len(by_trace)} traces, {cross//2} adjacent edges across the two assignments")


def graph_test():
    pairs = tuple(permutations(range(3), 2))
    factors = [((0, 1), pairs)]
    groups, slots, features = compile_data(2, 3, factors)
    assert len(features) == len(slots) == 12
    all_slots = (1 << 12)-1
    adj = [sum(1 << i for i in range(12) if z[2] & slots[i][2]) for z in slots]
    totals = []
    signatures = Counter()
    for a, b in pairs:
        pick = (a, 3+b, 6+pairs.index((a, b)))
        w = sum(1 << j for j in pick)

        @lru_cache(None)
        def count(used):
            if used == all_slots:
                return 1
            return sum(count(used | (1 << j)) for j in range(12)
                       if not (used >> j & 1) and
                       (w >> j & 1 or used & w & adj[j]))
        totals.append(count(0))
        part = defaultdict(list)
        for j, (g, value, _) in enumerate(slots):
            if g < 2:
                part[g, int(j not in pick)].append(j)
            else:
                mismatch = (value[0] != a) + 2*(value[1] != b)
                part[g, mismatch].append(j)
        assert sorted(map(len, part.values())) == [1, 1, 1, 1, 1, 2, 2, 3]
        for option in product(*(permutations(part[key]) for key in sorted(part))):
            seq = tuple(j for block in option for j in block)
            order = pick + tuple(j for j in seq if j not in pick)
            hist, winners = execute(slots, order)
            assert winners == set(pick)
            sig = (tuple(slots[j][0] for j in order), scores(slots, order, hist))
            signatures[sig] += 1
        for g, value, mask in slots:
            for z in range(8):
                vu, vv, edge = [(z >> h) & 1 for h in range(3)]
                state = sum(slots[j][2] for h, j in enumerate(pick) if z >> h & 1)
                if g < 2:
                    v = (vu, vv)[g]
                    expected = 4*v if value == (a, b)[g] else 3*v + edge
                else:
                    l, r = value[0] != a, value[1] != b
                    expected = (4-l-r)*edge + l*vu + r*vv
                assert (state & mask).bit_count() == expected
    assert min(totals) == max(totals) > 0
    assert list(signatures.values()) == [144]
    print(f"Three colors: {totals[0]} orders per coloring, "
          f"{sum(totals)} exact out of {factorial(12)}, 144 orders on one fixed trace")


def fiber_test():
    # A parity on x,y,z and an equality z=t. A missing z group is
    # possible. The present variables x and y can still change jointly.
    even = tuple(w for w in product(range(2), repeat=3) if sum(w) % 2 == 0)
    factors = [((0, 1, 2), even), ((2, 3), ((0, 0), (1, 1)))]
    groups, slots, features = compile_data(4, 2, factors)
    m = len(slots)
    all_slots = (1 << m) - 1
    full = (1 << len(features)) - 1
    adj = [sum(1 << i for i, z in enumerate(slots) if z[2] & s[2]) for s in slots]
    words = [x for x in product(range(2), repeat=4)
             if all(tuple(x[v] for v in scope) in allowed for scope, allowed in factors)]
    by_final = defaultdict(dict)
    for proposal in product(*([None] + g for g in groups)):
        ids = tuple(j for j in proposal if j is not None)
        target = 0
        for j in ids:
            target |= slots[j][2]
        if target.bit_count() != 4*len(ids) or not all(s[2] & target for s in slots):
            continue
        winners = sum(1 << j for j in ids)
        word = tuple(slots[j][1] if j is not None else 0 for j in proposal[:4])

        @lru_cache(None)
        def count(used):
            if used == all_slots:
                return 1
            return sum(count(used | (1 << j)) for j in range(m)
                       if not (used >> j & 1) and
                       (winners >> j & 1 or used & winners & adj[j]))

        assert word not in by_final[target]
        by_final[target][word] = count(0)
        count.cache_clear()
    assert sum(sum(c.values()) for c in by_final.values()) == factorial(m)
    partial = []
    for u, counts in by_final.items():
        missing = {i for i in range(len(groups))
                   if not u >> features['marker', i, 0] & 1}
        base = next(iter(counts))
        predicted = set()
        for x in words:
            lift = list(x) + [tuple(x[v] for v in scope) for scope, _ in factors]
            if any(lift[i] != 0 if i < 4 else any(lift[i]) for i in missing):
                continue
            predicted.add(tuple(a ^ b for a, b in zip(base, x)))
        assert set(counts) == predicted
        assert len(set(counts.values())) == 1 and min(counts.values()) > 0
        if u != full and len(counts) > 1:
            partial.append((len(counts), sum(counts.values())))
    assert partial
    print(f"Final vectors: {factorial(m)} orders, {len(by_final)} targets, "
          f"{len(partial)} imperfect targets with multiple winner sets")


def syndrome(rows, x):
    return sum(((x & h).bit_count() & 1) << j for j, h in enumerate(rows))


def span(rows):
    out = {0}
    for r in rows:
        out |= {x ^ r for x in out}
    return out


def code_test():
    # A finite CSS example, the [[7,1,3]] Steane code.
    rows = [sum(1 << (i-1) for i in range(1, 8) if i & (1 << j)) for j in range(3)]
    code = [x for x in range(128) if not syndrome(rows, x)]
    small = span(rows)
    assert len(code) == 16 and len(small) == 8 and small <= set(code)
    assert min(x.bit_count() for x in set(code) - small) == 3
    for m in range(128):
        if m.bit_count() < 3:
            assert Counter(x & m for x in small) == Counter(x & m for x in set(code)-small)
    checks = []
    copies = [[] for _ in range(10)]
    for j, h in enumerate(rows):
        a, b, c, d = [v for v in range(7) if h >> v & 1]
        checks.extend([(a, b, j+7), (j+7, c, d)])
    scopes = []
    n = 0
    for check in checks:
        scope = []
        for v in check:
            copies[v].append(n)
            scope.append(n)
            n += 1
        scopes.append(tuple(scope))
    assert n == 18
    even = tuple(w for w in product(range(2), repeat=3) if sum(w) % 2 == 0)
    factors = [(scope, even) for scope in scopes]
    for chain in copies:
        factors.extend(((i, j), ((0, 0), (1, 1))) for i, j in zip(chain, chain[1:]))
    groups, slots, features = compile_data(n, 2, factors)
    target = (1 << len(features))-1
    assert max(sum((x[2] >> i) & 1 for x in slots) for i in features.values()) <= 4
    local_rows = [sum(1 << v for v in scope) for scope, _ in factors]
    chosen = [chain[0] for chain in copies[:7]]

    def project(x):
        return sum(((x >> v) & 1) << j for j, v in enumerate(chosen))

    good = {}
    for y in range(1 << n):
        original = project(y)
        defects = syndrome(local_rows, y).bit_count()
        assert syndrome(rows, original).bit_count() <= 4*defects
        if not defects:
            assert original not in good
            good[original] = y
    assert set(good) == set(code)
    find = {(g, value): i for i, (g, value, _) in enumerate(slots)}

    def relabel(y):
        vals = [(y >> v) & 1 for v in range(n)]
        perm = []
        for g, label, _ in slots:
            if g < n:
                value = label ^ vals[g]
            else:
                value = tuple(c ^ vals[v] for c, v in zip(label, factors[g-n][0]))
            perm.append(find[g, value])
        transform = {}
        for f, i in features.items():
            dest = f if f[0] == 'marker' else (f[0], f[1], f[2] ^ vals[f[0]])
            transform[i] = features[dest]
        for j, (_, _, mask) in enumerate(slots):
            moved = sum(1 << v for u, v in transform.items() if mask >> u & 1)
            assert slots[perm[j]][2] == moved
        return perm

    actions = {x: relabel(y) for x, y in good.items()}
    zero = [ids[0] for ids in groups]
    seq = zero + [v for v in range(len(slots)) if v not in zero]
    assert execute(slots, seq)[0][-1] == target
    rng = Random(2601)
    experiments = [seq] + [rng.sample(seq, len(seq)) for _ in range(96)]
    comparisons = 0
    for order in experiments:
        hist, before = execute(slots, order)
        old_sig = scores(slots, order, hist)
        original_word = sum(slots[j][1] << k for k, v in enumerate(chosen)
                            for j in groups[v] if j in before)
        guesses = [Counter(), Counter()]
        for x, p in actions.items():
            image = [p[v] for v in order]
            new, after = execute(slots, image)
            assert scores(slots, image, new) == old_sig
            assert {p[v] for v in before} == after
            assert new[-1].bit_count() == hist[-1].bit_count()
            losses = (target ^ new[-1]).bit_count()
            word = 0
            for j, v in enumerate(chosen):
                winner = set(groups[v]) & after
                if winner:
                    word |= slots[winner.pop()][1] << j
            assert syndrome(rows, word).bit_count() <= 4*losses
            if losses == 0:
                assert word == (original_word ^ x)
            # Reveal the locations of both labels in any two original groups.
            pos = {w: i for i, w in enumerate(image)}
            for a, b in combinations(chosen, 2):
                guesses[int(x not in small)][a, b, pos[2*a], pos[2*b]] += 1
            comparisons += 1
        assert guesses[0] == guesses[1]
    print(f"CSS: {1<<n} expanded assignments, {len(good)} solutions, "
          f"{len(slots)} distinct examples, {len(features)} features, {comparisons} translated runs")
    subdivision_test(n, factors, copies, good, small)


def subdivision_test(n, factors, copies, good, small):
    """Compile the full construction for a [[7,1,3]] input."""
    eq = ((0, 0), (1, 1))
    base = list(factors)
    source = list(range(n))
    for chain in copies:
        if len(chain) == 1:
            base.append(((chain[0], len(source)), eq))
            source.append(chain[0])
    original_vars = len(source)
    lifted, equalities, paths = [], [], []
    for i, (scope, tuples) in enumerate(base):
        end = []
        for v in scope:
            path = []
            prev = v
            for _ in range(13):
                new = len(source)
                source.append(source[v])
                path.extend([len(base) + len(equalities), new])
                equalities.append(((prev, new), eq))
                prev = new
            end.append(prev)
            paths.append((v, path, i))
        lifted.append((tuple(end), tuples))
    expanded = lifted + equalities
    nvars = len(source)
    groups, slots, features = compile_data(nvars, 2, expanded)
    target = (1 << len(features))-1
    lookup = {(g, value): j for j, (g, value, _) in enumerate(slots)}
    # Partition groups into endpoint blocks and successive internal pairs.
    blocks = {v: v for v in range(original_vars)}
    blocks.update({nvars+i: nvars+i for i in range(len(base))})
    cuts = {}
    for e, (v, path, i) in enumerate(paths):
        inner = [item if k % 2 else nvars+item for k, item in enumerate(path)]
        blocks[inner[0]] = v
        blocks[inner[-1]] = nvars + i
        for j, g in enumerate(inner[1:-1]):
            blocks[g] = (e, j//2)
        for k in range(0, 26, 2):
            a, b = inner[k:k+2]
            cuts[frozenset([blocks[a], blocks[b]])] = {a, b}
    assert len(cuts) == 13*len(paths) and len(blocks) == len(groups)
    # Index all examples by coordinate to find the blocking winners.
    by_feature = defaultdict(set)
    for j, (_, _, mask) in enumerate(slots):
        while mask:
            f = mask & -mask
            by_feature[f].add(j)
            mask ^= f
    assert len(by_feature) == len(features)
    assert max(map(len, by_feature.values())) <= 4
    conflicts = [set() for _ in slots]
    for ids in by_feature.values():
        for j in ids:
            conflicts[j].update(ids - {j})

    # For every initial codeword, refreshing with the complement to B
    # after averaging over B gives precisely uniform weight on C.
    generator = min(set(good) - small, key=lambda x: (x.bit_count(), x))
    for x in good:
        assert Counter(x ^ b ^ d for b in small for d in (0, generator)) == Counter(good.keys())
    covers = {}
    for word, lift in good.items():
        assignment = [(lift >> v) & 1 for v in source]
        values = assignment + [tuple(assignment[v] for v in scope) for scope, _ in expanded]
        cover = frozenset(lookup[i, z] for i, z in enumerate(values))
        assert len(cover) == len(groups)
        covers[word] = cover
    universe = set(range(len(slots)))
    rng = Random(878)
    orders = [sorted(w) + sorted(universe - w) for w in covers.values()]
    orders.extend(rng.sample(range(len(slots)), len(slots)) for _ in range(16))
    for k, order in enumerate(orders):
        history, winners = execute(slots, order)
        assert (history[-1] == target) == (k < len(covers))
        counts = Counter()
        for j in universe - winners:
            scope = {slots[w][0] for w in conflicts[j] & winners}
            boundary = frozenset(blocks[g] for g in scope)
            assert 1 <= len(boundary) <= 2
            if len(boundary) == 2:
                counts[boundary] += 1
                assert cuts[boundary] <= scope
        assert max(counts.values(), default=0) <= 2
        if history[-1] == target:
            assert len(counts) == len(cuts) and min(counts.values()) == 2
    # A minimum-weight logical difference has a single component here.
    left, right = covers[0], covers[generator]
    diff = left ^ right
    a = min(left - right)
    b = min(conflicts[a] & diff)
    prefix = [a, b]
    seen = {a, b}
    for v in prefix:
        for j in sorted((conflicts[v] & diff) - seen):
            seen.add(j)
            prefix.append(j)
    assert seen == diff
    order = prefix + sorted(left & right) + sorted(universe - left - right)
    assert execute(slots, order)[1] == left
    order[0], order[1] = order[1], order[0]
    assert execute(slots, order)[1] == right
    print(f"Subdivision: {len(slots)} examples, {len(features)} features, "
          f"{len(cuts)} boundaries on {len(orders)} runs, one swap replaces {len(diff)//2} winners")


def transfer_step(poly):
    """Integrate u out of P(u,v) max(u,v,w) to get P'(v,w).

    The two dictionaries hold the polynomials for u<v and u>v.
    """
    smaller, larger = poly
    low, high = defaultdict(Fraction), defaultdict(Fraction)
    for (i, j), c in smaller.items():
        low[i+1+j, 1] += c / (i+1)
        high[i+2+j, 0] += c / (i+1)
    for (i, j), c in larger.items():
        # v<w: split [v,1] at w. For v>w the maximum is u throughout.
        low[j, i+2] += c / (i+1) - c / (i+2)
        low[i+1+j, 1] -= c / (i+1)
        low[j, 0] += c / (i+2)
        high[j, 0] += c / (i+2)
        high[i+2+j, 0] -= c / (i+2)
    return [{k: v for k, v in p.items() if v} for p in (low, high)]


def path_message(x, m):
    """Left boundary factors, then all variable triples ending on the path."""
    a, b = x
    message = []
    for low in (True, False):
        # For the first two free keys u,v the factors are
        # max(a,b,u) and max(b,u,v).
        i = int(a == b == 0) + int(not low and b == 0)
        j = int(low and b == 0)
        message.append({(i, j): Fraction(1)})
    for _ in range(2*m - 2):
        message = transfer_step(message)
    return message


def close_path(message, y):
    """Multiply by max(u,v,c) max(v,c,d) and integrate the final pair."""
    c, d = y
    value = Fraction(0)
    for low, poly in zip((True, False), message):
        for (i, j), coeff in poly.items():
            i += int(not low and c == 0)
            j += int(low and c == 0) + int(c == d == 0)
            value += coeff / ((i + j + 2) * ((i if low else j) + 1))
    return value


def simplex_integral(x, y, m):
    """Independent check by integrating over ordered simplexes."""
    n = 2*m
    result = Fraction(0)
    for ranks in permutations(range(1, n+1)):
        line = tuple(i*(n+1) for i in x) + ranks + tuple(i*(n+1) for i in y)
        powers = Counter(max(line[i:i+3]) for i in range(n+2))
        term, degree = Fraction(1), 0
        for k in range(1, n+1):
            degree += powers[k]
            term /= degree + k
        result += term
    return result


def contraction_test():
    ends = list(product(range(2), repeat=2))
    one = (1, 1)
    checks = 0
    for m in (1, 2, 3, 12):
        t = {}
        for x in ends:
            p = path_message(x, m)
            for y in ends:
                t[x, y] = close_path(p, y)
                if m <= 3:
                    assert t[x, y] == simplex_integral(x, y, m)
                    checks += 1
        assert all(t[x, y] == t[y[::-1], x[::-1]] > 0 for x in ends for y in ends)
        dev = max(abs(t[x, y]*t[one, one] / (t[x, one]*t[one, y]) - 1)
                  for x in ends for y in ends)
        assert 0 < dev <= 3*Fraction(2, 3)**m
    assert 3*Fraction(2, 3)**12 < Fraction(1, 32)
    assert Fraction(31, 33)**3 > Fraction(3, 4)
    print(f"Path integrals: {checks} exact simplex comparisons, "
          f"16 boundary pairs at m=12, max |R-1| = {float(dev):.8e}")


def balanced_test():
    """The Section 26 augmentation on the arity-three Steane system."""
    even = tuple(w for w in product(range(2), repeat=3) if sum(w) % 2 == 0)
    eq = ((0, 0), (1, 1))
    s = 10
    scopes, reduced = [], []
    for i in range(3):
        a, b, c, d = [v for v in range(7) if (v+1) >> i & 1]
        scopes.extend([(a, b, 7+i), (7+i, c, d)])
        reduced.append((a, b))
    parents = [(i-1)//2 for i in range(1, s)]
    # x, y, a, then b without a root output.
    owner = list(range(s))*3 + list(range(1, s))
    scopes.extend((i, s+i, 2*s+i) for i in range(s))
    scopes.extend((s+i, s+p, 3*s+i-1) for i, p in enumerate(parents, 1))
    occ = [[] for _ in owner]
    source, base, fsrc = [], [], []
    for scope in scopes:
        copy_ids = []
        for v in scope:
            occ[v].append(len(source))
            copy_ids.append(len(source))
            source.append(v)
        base.append((tuple(copy_ids), even))
        fsrc.append(scope)
    for v, copies in enumerate(occ):
        if len(copies) == 1:
            copies.append(len(source))
            source.append(v)
        for i, j in zip(copies, copies[1:]):
            base.append(((i, j), eq))
            fsrc.append((v, v))
    factors, lifted = [], []
    for scope, allowed in base:
        end = []
        for v in scope:
            for _ in range(13):
                new = len(source)
                factors.append(((v, new), eq))
                fsrc.append((source[v],)*2)
                source.append(source[v])
                v = new
            end.append(v)
        # Keep the new equality factors after the original base.
        lifted.append((tuple(end), allowed))
    factors = lifted + factors
    n = len(source)
    groups, slots, features = compile_data(n, 2, factors)
    target = (1 << len(features))-1
    lookup = {(g, value): j for j, (g, value, _) in enumerate(slots)}
    left = [g[0] for g in groups]
    universe = set(range(len(slots)))
    cases = 0
    for original in product(range(2), repeat=7):
        x = list(original) + [original[i] ^ original[j] for i, j in reduced]
        if any(sum(x[i] for i in scope) % 2 for scope in scopes[:6]):
            continue
        vals = x + [1]*s + [v ^ 1 for v in x] + [0]*(s-1)
        assignment = [vals[v] for v in source]
        labels = assignment + [tuple(assignment[v] for v in scope) for scope, _ in factors]
        right = [lookup[g, value] for g, value in enumerate(labels)]
        block = {g: owner[v] for g, v in enumerate(source) if vals[v]}
        edges = defaultdict(set)
        for i, (scope, _) in enumerate(factors):
            active = [v for v in scope if assignment[v]]
            if not active:
                continue
            g = n + i
            if 6 <= i < 6+s:
                block[g] = i-6
            elif 6+s <= i < 6+2*s-1:
                block[g] = i-6-s+1
            else:
                block[g] = owner[next(v for v in fsrc[i] if vals[v])]
            for v in active:
                edges[g].add(v)
                edges[v].add(g)
                assert slots[left[v]][2] & slots[right[g]][2]
                assert slots[left[g]][2] & slots[right[v]][2]
        assert set(block) == {i for i in range(len(groups)) if left[i] != right[i]}
        visited, order = set(), []
        for b in range(s):
            nodes = {v for v in block if block[v] == b}
            root = min(nodes) if not b else next(
                v for v in sorted(nodes) if any(block[w] == parents[b-1] for w in edges[v]))
            queue = [root]
            visited.add(root)
            for v in queue:
                order.extend((left[v], right[v]))
                for w in sorted((edges[v] & nodes) - visited):
                    visited.add(w)
                    queue.append(w)
            assert set(queue) == nodes
        order.extend(sorted(set(left) & set(right)))
        order.extend(sorted(universe - set(left) - set(right)))
        assert len(order) == len(universe)
        for wanted in (left, right):
            history, chosen = execute(slots, order)
            assert history[-1] == target and chosen == set(wanted)
            order[0], order[1] = order[1], order[0]
        cases += 1
    assert cases == 16
    print(f"Balanced tree: {len(slots)} examples, {s} blocks, {cases} adjacent bridges")


def path_test():
    # All greedy outcomes on all five-vertex graphs. For every set of
    # priorities (arrival order), try all single deletions/reinsertions.
    n = 5
    edges = list(combinations(range(n), 2))
    orders = list(permutations(range(n)))
    changes = {}
    for p in orders:
        for i in range(n):
            rest = p[:i] + p[i+1:]
            changes[p, i] = [rest[:j]+(p[i],)+rest[j:] for j in range(n) if i != j]
    size = 0
    for bits in range(1 << len(edges)):
        adj = [0]*n
        for k, (a, b) in enumerate(edges):
            if bits >> k & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        results = {}
        for p in orders:
            accepted = 0
            for v in p:
                if not accepted & adj[v]:
                    accepted |= 1 << v
            results[p] = accepted
        for p in orders:
            for i, edit in enumerate(p):
                for q in changes[p, i]:
                    diff = results[p] ^ results[q]
                    earlier = 0
                    for v in p:
                        if v == edit or not (diff >> v & 1):
                            continue
                        assert adj[v] & (earlier | (1 << edit)) & diff
                        earlier |= 1 << v
                    size += 1
    print(f"Greedy paths: {1 << len(edges)} graphs, {size} single-item moves")


if __name__ == "__main__":
    greedy_test()
    graph_test()
    fiber_test()
    code_test()
    path_test()
    contraction_test()
    balanced_test()
