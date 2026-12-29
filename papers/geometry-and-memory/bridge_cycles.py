"""Finite checks for cycle calibration and the chromatic obstruction.

Pure Python. A channel here reports one of a list of permutations. Given
(x,z) it chooses uniformly among all entries carrying x to z. Repeated
entries represent different letters. Combining two Latin lists tests noisy
refinements and non-sharp supports as well as deterministic Latin tables.
"""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product


def compose(p, q):
    return tuple(p[j] for j in q)


def inverse(p):
    return tuple(p.index(j) for j in range(len(p)))


def latin_lists(q):
    # Sort permutations by their value at the first state, removing label order.
    return tuple(tuple(p) for p in product(*[
        [g for g in permutations(range(q)) if g[0] == i] for i in range(q)])
                 if all(len({g[x] for g in p}) == q for x in range(1, q)))


def contains_group(S):
    q = len(next(iter(S)))
    return len(S) == q and all(compose(f, g) in S for f in S for g in S)


def coset_order(S):
    # Return the order of the normalizing coset, or 0 if no such coset exists.
    q = len(next(iter(S)))
    g = min(S)
    H = frozenset(compose(inverse(g), f) for f in S)
    if not contains_group(H) or {compose(h, g) for h in H} != S:
        return 0
    p = tuple(range(q))
    for k in range(1, 25):
        p = compose(p, g)
        if p in H:
            return k
    raise AssertionError("Unexpected coset order")


def saturation_table(S, words):
    # On a cycle, joint density relative to independent letters equals
    # the number of fixed states of the composite. Thus equality in the
    # log(q) bound holds exactly when every such count is zero or q.
    q = len(next(iter(S)))
    alphabet = {1: S, -1: frozenset(inverse(p) for p in S)}
    identity = tuple(range(q))

    @lru_cache(None)
    def advance(states, step):
        return frozenset(compose(p, f) for f in states for p in alphabet[step])

    @lru_cache(None)
    def reachable(w):
        if not w:
            return frozenset([identity])
        return advance(reachable(w[:-1]), w[-1])

    @lru_cache(None)
    def accepts(states):
        return all(sum(i == x for i, x in enumerate(p)) in (0, q)
                   for p in states)

    ans = {w: accepts(reachable(w)) for w in words}
    advance.cache_clear()
    reachable.cache_clear()
    accepts.cache_clear()
    return ans


def orientation_masks(m):
    # Bit j encodes orientation j, with 1 meaning "forward" for a given edge.
    total = 1 << m
    all_bits = (1 << total)-1
    out = []
    for i in range(m):
        k = 1 << i
        # Repeat k zero bits followed by k one bits.
        if k < 8:
            v = bytes([{1: 170, 2: 204, 4: 240}[k]]) * (total//8)
        else:
            v = (bytes(k//8)+bytes([255])*(k//8)) * (total//(2*k))
        out.append(int.from_bytes(v, "little"))
    return all_bits, out


def fundamental(n, edges):
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        adj[a].append((b, i, 1))
        adj[b].append((a, i, -1))
    reached, tree = {n-1}, set()
    queue = deque(reached)
    while queue:
        v = queue.popleft()
        for w, i, sign in adj[v]:
            if w not in reached:
                reached.add(w)
                tree.add(i)
                queue.append(w)
    assert len(tree) == n-1
    for i, (a, b) in enumerate(edges):
        if i not in tree:
            queue = deque([(b, [(i, 1)])])
            seen = {b}
            while queue:
                v, path = queue.popleft()
                if v == a:
                    yield path
                    break
                for w, j, sign in adj[v]:
                    if w not in seen and j in tree:
                        seen.add(w)
                        queue.append((w, path+[(j, sign)]))


def col_count(n, edges, p):
    # Normalize one colour for the connected graph. C2 is the single edge.
    nbr = [set() for _ in range(n)]
    for i, j in edges:
        nbr[i].add(j)
        nbr[j].add(i)
    assignment = {n-1: 0}

    def extend():
        if len(assignment) == n:
            return 1
        v = max(set(range(n))-assignment.keys(),
                key=lambda u: len(nbr[u] & assignment.keys()))
        count = 0
        for c in range(p):
            if all((c-assignment[u]) % p in (1, p-1)
                   for u in nbr[v] & assignment.keys()):
                assignment[v] = c
                count += extend()
                del assignment[v]
        return count
    return extend()


def graph_checks(name, n, edges):
    cycles = list(fundamental(n, edges))
    assert len(cycles) == len(edges)-n+1
    universe, positive = orientation_masks(len(edges))
    good = {d: universe for d in range(2, n+1)}
    for cycle in cycles:
        local = Counter()
        for word in product((1, -1), repeat=len(cycle)):
            bits = universe
            for sign, (i, ref) in zip(word, cycle):
                bits &= positive[i] if sign == ref else universe ^ positive[i]
            local[abs(sum(word))] |= bits
        assert sum(v.bit_count() for v in local.values()) == universe.bit_count()
        for d in good:
            good[d] &= sum(v for s, v in local.items() if not s % d)
    for p in (2, 3, 5):
        if p > n:
            continue
        colourings = col_count(n, edges, p)
        assert bool(good[p]) == bool(colourings)
        if p > 2:
            assert good[p].bit_count() == colourings
    primitive = universe
    for mask in good.values():
        primitive &= universe ^ mask
    assert primitive == universe if name in ("K4", "Grotzsch") else primitive != universe
    print(f"{name:<10} {len(edges):2} {len(cycles):3} {universe.bit_count():9}"
          f" {primitive.bit_count():9} {good[2].bit_count():8} {good[3].bit_count():8}")
    return {len(cycle) for cycle in cycles}


def check_permutations(lengths):
    words = [w for k in sorted(lengths) for w in product((1, -1), repeat=k)]
    for q in (2, 3, 4):
        latin = latin_lists(q)
        checks = 0
        channels = set()
        for A, B in combinations_with_replacement(latin, 2):
            assert all(sum(p[i] == j for p in A+B) == 2
                       for i in range(q) for j in range(q))
            channels.add(frozenset(A+B))
        histogram = Counter()
        for S in channels:
            outcomes = saturation_table(S, words)
            d = coset_order(S)
            histogram[d] += 1
            assert (d == 1) == contains_group(S)
            for w, answer in outcomes.items():
                # Even alternating cycles alone can admit additional lists.
                if len(w) % 2 or d:
                    assert answer == bool(d and sum(w) % d == 0)
                    checks += 1
        print(f"q={q}: {len(latin)} Latin lists, {len(channels)} supports,"
              f" {checks} tests, orders {dict(sorted(histogram.items()))}.")


def gauge(q, p, a, op, n, colours, edges):
    alpha = tuple(a)
    identity = tuple(range(q))
    powers = [identity]
    for _ in range(p):
        powers.append(compose(alpha, powers[-1]))
    assert powers[p] == identity and len(set(powers[:-1])) == p
    assert all(alpha[op(x, z)] == op(alpha[x], alpha[z]) for x, z in product(range(q), repeat=2))
    assert len(colours) == n
    for i, j in edges:
        if (colours[j]-colours[i]) % p != 1:
            i, j = j, i
        assert (colours[j]-colours[i]) % p == 1
        f, g = powers[colours[i]], powers[colours[j]]
        for x, z in product(range(q), repeat=2):
            # W_twisted(f(x),g(z)) is g(W_ordinary(x,z)).
            assert op(alpha[f[x]], g[z]) == g[op(x, z)]
    ordinary = {tuple(next(z for z in range(q) if op(x, z) == y)
                      for x in range(q)) for y in range(q)}
    twisted = {compose(h, alpha) for h in ordinary}
    assert contains_group(ordinary) and not contains_group(twisted)
    w = (1, 1, -1)
    assert not saturation_table(frozenset(twisted), [w])[w]
    print(f"q={q}, order {p}: {len(edges)*q*q} gauge identities."
          " Twisted transitive triangle fails.")


def ring(n):
    return [(i, (i+1) % n) for i in range(n)]


if __name__ == "__main__":
    assert __debug__
    gro = (ring(5) + [(i, 5+(i+s) % 5) for i in range(5) for s in (-1, 1)]
           + [(5+i, 10) for i in range(5)])
    c4 = [0, 1, 0, 1, 2]*2+[3]
    assert all(c4[i] != c4[j] for i, j in gro)
    assert all(sum(i in triple and j in triple for i, j in gro) < 3
               for triple in combinations(range(11), 3))
    assert col_count(11, gro, 3) == 0
    lengths = {3, 4, 5, 6, 7}
    print("Graph       m   k    trials     gcd=1    mod 2    mod 3")
    for item in [("K3", 3, ring(3)), ("C4", 4, ring(4)), ("C5", 5, ring(5)),
                 ("K4", 4, list(combinations(range(4), 2))), ("Grotzsch", 11, gro)]:
        lengths |= graph_checks(*item)
    print("Grotzsch graph has no triangle, needs four colours and admits four.")
    check_permutations(lengths)
    gauge(3, 2, (0, 2, 1), lambda x, z: (z-x) % 3, 4, [0, 1, 0, 1], ring(4))
    gauge(4, 3, (0, 2, 3, 1), int.__xor__, 5, [0, 1, 2, 0, 1], ring(5))
    gauge(11, 5, [(3*x) % 11 for x in range(11)],
          lambda x, z: (z-x) % 11, 5, list(range(5)), ring(5))
