"""Finite checks for the extremal recovery value of permutation channels.

All masses are integers or Fractions. An entry w[f] assigns letter f the
marginal probability w[f]/sum(w). Balance makes the conditional distribution
at either endpoint the same as the marginal. A letter f transports x to f[x].
Run with python3 -B anchors.py. Only the standard library is needed.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations


def compose(g, f):
    return tuple(g[x] for x in f)


def transitive_subgroups(q, perms):
    """Enumerate all labelled subgroups by adjoining one generator at a time."""
    unit = tuple(range(q))
    known = {frozenset([unit])}
    todo = [(frozenset([unit]), ())]
    while todo:
        group, gens = todo.pop()
        if len({g[0] for g in group}) == q:
            yield group
        for f in perms:
            if f in group:
                continue
            newgens = gens + (f,)
            closure = {unit}
            stack = [unit]
            while stack:
                a = stack.pop()
                for b in newgens:
                    c = compose(b, a)
                    if c not in closure:
                        closure.add(c)
                        stack.append(c)
            found = frozenset(closure)
            if found not in known:
                known.add(found)
                todo.append((found, newgens))


def latin_supports(q, perms):
    """One permutation per image of zero, with disjoint permutation graphs."""
    choices = [[f for f in perms if f[0] == y] for y in range(q)]

    def extend(prefix):
        if len(prefix) == q:
            yield prefix
            return
        for f in choices[len(prefix)]:
            if all(all(a != b for a, b in zip(f, g)) for g in prefix):
                yield from extend(prefix + (f,))

    yield from extend(())


def triangle_masks(q, w):
    """Count triples f,g,h by the set of inputs where g(f(x)) = h(x).

    Conditional on one true anchor x, each triple has probability
    q*w[f]*w[g]*w[h]/sum(w)^3 if compatible, zero otherwise.
    """
    pairs = Counter()
    for f, u in w.items():
        for g, v in w.items():
            pairs[compose(g, f)] += u*v
    counts = Counter()
    for path, u in pairs.items():
        for direct, v in w.items():
            mask = frozenset(x for x in range(q) if path[x] == direct[x])
            counts[mask] += u*v
    total = sum(w.values())**3
    assert sum(counts.values()) == total
    kernels = []
    for x in range(q):
        row = {s: F(q*n, total) for s, n in counts.items() if x in s}
        assert sum(row.values()) == 1
        kernels.append(row)
    return kernels


def audit(q, perms, w):
    """Compare triangle survival with independently enumerated symmetries."""
    n = sum(w.values())
    assert all(v > 0 for v in w.values())
    for x in range(q):
        counts = Counter()
        for f, v in w.items():
            counts[f[x]] += v
        assert all(q*counts[y] == n for y in range(q))
    central = [c for c in perms if all(compose(c, f) == compose(f, c) for f in w)]
    k = len(central)
    assert q % k == 0
    orbits = [frozenset(c[x] for c in central) for x in range(q)]
    masks = triangle_masks(q, w)
    eta = q * F(min(w.values()), n)**3
    for x, row in enumerate(masks):
        assert len(orbits[x]) == k
        assert frozenset.intersection(*row) == orbits[x]
        for y in range(q):
            reject = sum(p for s, p in row.items() if y not in s)
            if y in orbits[x]:
                assert reject == 0
            else:
                assert reject >= eta
    closed = all(compose(g, f) in w for f in w for g in w)
    regular = len(w) == q and closed
    gain = F(q//k - 1, q-1)
    assert (gain == 0) == regular
    assert regular or gain >= F(1, q-1)
    return k, masks, orbits


def image(f, subset):
    return frozenset(f[x] for x in subset)


def prefix(q, w, name):
    """Exact recursion on a spine with one pendant triangle per site.

    A bridge takes the spine state to its triangle anchor. Pull back the
    triangle mask through that bridge and then transport the remaining
    candidates along the next spine edge. The final extra transport preserves
    cardinality. A connected observation has a uniform feasible posterior.
    """
    k, masks, orbits = audit(q, tuple(permutations(range(q))), w)
    probs = {f: F(v, sum(w.values())) for f, v in w.items()}
    survivors = {}
    for x in range(q):
        row = defaultdict(F)
        for f, p in probs.items():
            for s, r in masks[f[x]].items():
                row[frozenset(a for a in range(q) if f[a] in s)] += p*r
        assert sum(row.values()) == 1
        survivors[x] = row
    state = {(x, frozenset(range(q))): F(1, q) for x in range(q)}
    bound = max((sum(p for s, p in masks[x].items() if y in s)
                 for x in range(q) for y in range(q) if y not in orbits[x]),
                default=F(0))
    cap = F(q//k-1, q-1)
    print(f"{name}, |C|={k}, gain ceiling={cap}, worst pair survival={bound}")
    last = F(0)
    for m in range(1, 13):
        nxt = defaultdict(F)
        for (x, possible), mass in state.items():
            for mask, a in survivors[x].items():
                for g, b in probs.items():
                    nxt[g[x], image(g, possible & mask)] += mass*a*b
        state = nxt
        assert sum(state.values()) == 1
        assert all(orbits[x] <= s for x, s in state)
        failure = sum(v for (_, s), v in state.items() if len(s) > k)
        accuracy = sum(v / len(s) for (_, s), v in state.items())
        gain = (q*accuracy - 1) / (q-1)
        assert failure <= (q-k)*bound**m
        assert last <= gain <= cap
        assert cap - gain <= cap*failure
        if name.startswith("D4"):
            assert failure == bound**m and gain == (1-failure)/3
        if name == "S4":
            assert failure == 3*F(1, 3)**m - 2*F(1, 6)**m
        last = gain
        if m in (1, 2, 4, 8, 12):
            print(f"  m={m:2d}  outside orbit survives={str(failure):>18}  gain={gain}")


def main():
    print("All labelled transitive subgroups and all balanced q-letter supports.")
    print(" q   subgroups    supports    zero gain (groups, supports)")
    for q in range(2, 6):
        perms = tuple(permutations(range(q)))
        totals, zero = [], []
        for supports in (transitive_subgroups(q, perms), latin_supports(q, perms)):
            count = passed = 0
            for support in supports:
                k, _, _ = audit(q, perms, dict.fromkeys(support, 1))
                count += 1
                passed += int(k == q)
            totals.append(count)
            zero.append(passed)
        assert totals[1] == (1, 2, 24, 1344)[q-2]
        assert zero[0] == zero[1]
        print(f"{q:2d} {totals[0]:11d} {totals[1]:11d}    {tuple(zero)}")
    rotations = {tuple((x+a) % 4 for x in range(4)) for a in range(4)}
    reflections = {tuple((a-x) % 4 for x in range(4)) for a in range(4)}
    prefix(4, dict.fromkeys(rotations | reflections, 1), "D4")
    prefix(4, dict.fromkeys(rotations, 2) | dict.fromkeys(reflections, 1), "D4 weighted")
    prefix(4, dict.fromkeys(permutations(range(4)), 1), "S4")
    print("Balance, triangle separation, the gain gap and exact prefix checks passed.")


if __name__ == "__main__":
    main()
