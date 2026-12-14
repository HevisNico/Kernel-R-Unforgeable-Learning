"""Repeatable M2 deletion with a fixed budget of residual parity checks.

After parity elimination, each of m ternary ports sees a space of directions
of dimension at most two. The weight of a direction counts the spaces using
it. A maximum-weight basis B minimizes the total deficit k, the sum over
ports of dim(U) - |B intersect U|. Extra coordinates then cost at most k
parity checks. The budget p = min(m, k) gives k <= 2p.

If k < m, select a port of deficit zero. Pinning a lesson there kills a
basis vector, identifies two basis vectors, or leaves the directions alone.
The distinct nonzero images of the basis remain independent. Each port
loses at most as many basis members as dimensions, so recomputing cannot
increase k. If k >= m, removing a triple already decreases m. Inconsistent
parity remains inconsistent after pinning. This makes the cap repeatable.

AboveCap marks abstention. The mixed 2-CNF subproblem uses the parameter
of Arvind and Guruswami, IPEC 2021, doi:10.4230/LIPIcs.IPEC.2021.5.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from random import Random
from types import SimpleNamespace

from model import (
    Record, positions, wire_gates,
)


class AboveCap(Exception):
    """The input is outside the promised class. It may have a repair."""


def affine(n, rows):
    """Parametrize each writer by an affine form. Bit zero is its constant."""
    pivots = {}
    for row in rows:
        mask = 1 | sum(2 << i for i in row)
        while mask > 1:
            i = mask.bit_length()-2
            if i not in pivots:
                pivots[i] = mask ^ (2 << i)
                break
            mask ^= (2 << i) | pivots[i]
        if mask == 1:
            return None
    forms = []
    d = 0
    for i in range(n):
        if i not in pivots:
            d += 1
            forms.append(1 << d)
        else:
            f = pivots[i] & 1
            for j in positions(pivots[i] >> 1):
                f ^= forms[j]
            forms.append(f)
    return forms


def weighted_basis(spaces):
    """Greedy maximum-weight independent directions, plus coordinate lookup."""
    weight = Counter(v for space in spaces for v in space)
    pivots, selected = {}, {}

    def express(v):
        code = 0
        while v:
            lead = v.bit_length()-1
            if lead not in pivots:
                break
            vec, mask = pivots[lead]
            v ^= vec
            code ^= mask
        return v, code

    for v in sorted(weight, key=lambda a: (-weight[a], a)):
        rem, code = express(v)
        if rem:
            j = len(selected)
            selected[v] = j
            pivots[rem.bit_length()-1] = rem, code ^ (1 << j)
    return selected, express, weight


def two_sat(n, clauses):
    """Obtain one model by contracting strongly connected components."""
    adj = [[] for _ in range(2*n)]
    rev = [[] for _ in range(2*n)]

    def lit(x):
        return 2*(abs(x)-1) + int(x < 0)

    for clause in clauses:
        if not clause:
            return None
        a, b = lit(clause[0]), lit(clause[-1])
        for x, y in ((a ^ 1, b), (b ^ 1, a)):
            adj[x].append(y)
            rev[y].append(x)
    seen, order = set(), []
    for i in range(2*n):
        if i in seen:
            continue
        pending = [i]
        while pending:
            x = pending.pop()
            if x < 0:
                order.append(~x)
            elif x not in seen:
                seen.add(x)
                pending.append(~x)
                pending.extend(adj[x])
    label = [-1]*(2*n)
    for k, i in enumerate(reversed(order)):
        if label[i] >= 0:
            continue
        stack = [i]
        while stack:
            x = stack.pop()
            if label[x] < 0:
                label[x] = k
                stack.extend(rev[x])
    if any(label[i] == label[i+1] for i in range(0, 2*n, 2)):
        return None
    return sum(1 << i for i in range(n) if label[2*i] > label[2*i+1])


def mixed_sat(n, clauses, parity, stats=None):
    """2-CNF with homogeneous parity checks. Deterministic n^O(len(parity))."""
    if stats is not None:
        stats.update(bits=n, parity=len(parity), tried=0, closures=0)
    base = two_sat(n, clauses)
    if base is None:
        return None
    if not any((row & base).bit_count() & 1 for row in parity):
        return base
    # In flip coordinates the all-zero assignment satisfies the 2-CNF.
    # A true set must be closed under implications and avoid exclusion pairs.
    adj = [set() for _ in range(n)]
    conflicts = []
    for c in clauses:
        u, v = c[0], c[-1]
        a, b = abs(u)-1, abs(v)-1
        ua = bool(base >> a & 1) == (u > 0)
        vb = bool(base >> b & 1) == (v > 0)
        if ua and vb:
            conflicts.append((1 << a) | (1 << b))
        elif ua:
            adj[a].add(b)
        elif vb:
            adj[b].add(a)
        else:
            raise ArithmeticError("Invalid 2-SAT model")
    closures = set()
    for i in range(n):
        todo, mask = [i], 0
        while todo:
            x = todo.pop()
            if not (mask >> x) & 1:
                mask |= 1 << x
                todo.extend(adj[x])
        if all(mask & pair != pair for pair in conflicts):
            closures.add(mask)
    # A minimal successful flip set has at most t source components:
    # otherwise their t-bit syndromes have a nonempty zero-sum subfamily.
    if stats is not None:
        stats["closures"] = len(closures)
    for count in range(1, min(len(closures), len(parity))+1):
        for chosen in combinations(sorted(closures), count):
            if stats is not None:
                stats["tried"] += 1
            change = 0
            for mask in chosen:
                change |= mask
            if any(change & pair == pair for pair in conflicts):
                continue
            candidate = base ^ change
            if all((row & candidate).bit_count() % 2 == 0 for row in parity):
                return candidate
    return None


@dataclass(frozen=True)
class Step:
    parameter: int
    triples: int
    deficit: int
    extra_checks: int
    cover: object       # frozenset of supports, None iff impossible
    deletion: object    # blocked support, None if no conflict


def analyze(record, cap=2, stats=None):
    """Solve and choose. Only uses public input. cap=None allows exponential time."""
    lessons = record.order[:-1]
    at = {p: [] for p in sorted(record.ports)}
    for i, lesson in enumerate(lessons):
        for p in lesson:
            at[p].append(i)
    blocked = set(record.blocked)
    conflicts = [r for r in at.values() if sum(lessons[i] in blocked for i in r) == 2]
    triples = [r for r in at.values() if len(r) == 3]
    m = len(triples)
    f = affine(len(lessons), at.values())
    if f is None:
        drop = next((lessons[i] for r in conflicts for i in r if lessons[i] in blocked), None)
        return Step(0, m, 0, 0, None, drop)
    # In a ternary row the three directions sum to zero. Their nonzero
    # values are precisely all the nonzero vectors in their joint span.
    spaces = [set(f[i] >> 1 for i in row) - {0} for row in triples]
    basis, express, weight = weighted_basis(spaces)
    deficit = [len(vs).bit_length() - sum(v in basis for v in vs) for vs in spaces]
    k = sum(deficit)
    parameter = min(m, k)
    if cap is not None and parameter > cap:
        raise AboveCap(f"p={parameter}, m={m}, k={k} exceeds cap={cap}")

    # Complete the coordinates of the chosen basis by one auxiliary bit
    # per distinct required direction that is missing. Each costs one XOR.
    ids = dict(basis)
    clauses, parity = [], []
    for row, vs in zip(triples, spaces):
        bad = {}
        for i in row:
            v, target = f[i] >> 1, 1 ^ (f[i] & 1)
            if (v == 0 and target) or (v in bad and bad[v] != target):
                break  # 111 is already impossible.
            bad[v] = target
        else:
            chosen = sorted(vs, key=lambda v: (v not in basis, -weight[v], v))[:len(vs).bit_length()]
            clause = []
            for v in chosen:
                if v not in ids:
                    unused, mask = express(v)
                    assert not unused
                    ids[v] = len(ids)
                    parity.append(mask | (1 << ids[v]))
                clause.append((ids[v]+1) * (1 if bad[v] == 0 else -1))
            clauses.append(tuple(clause))
    assert len(parity) <= k <= 2*parameter
    model = mixed_sat(len(ids), clauses, parity, stats)
    cover = None
    if model is not None:
        # Occurring directions are coordinates on the dual space. Choose
        # any compatible extension to the underlying free parameters.
        piv = {}
        for v, j in basis.items():
            value = (model >> j) & 1
            while v:
                i = v.bit_length()-1
                if i not in piv:
                    piv[i] = v ^ (1 << i), value
                    break
                a, b = piv[i]
                v ^= (1 << i) | a
                value ^= b
        point = 0
        for i in sorted(piv):
            mask, rhs = piv[i]
            point |= (rhs ^ ((point & mask).bit_count() & 1)) << i
        cover = frozenset(s for s, v in zip(lessons, f)
                          if (v & 1) ^ (((v >> 1) & point).bit_count() & 1))
        if any(sum(lessons[i] in cover for i in r) != 1 for r in at.values()):
            raise ArithmeticError("Returned candidate is not a cover")
    drop = None
    if conflicts:
        if m:
            # When k<m, at least one triple has no missing dimension.
            # Remove there so the parameter cannot grow in the quotient.
            row = triples[deficit.index(0)] if k < m else triples[0]
        else:
            row = conflicts[0]   # Only a binary conflict at D can remain.
        drop = next(lessons[i] for i in row if lessons[i] in blocked
                    and (cover is None or lessons[i] not in cover))
    return Step(parameter, m, k, len(parity), cover, drop)


def selector(record, cap=2):
    return analyze(record, cap).deletion


def iterate(record, cap=2):
    """Recompute from scratch after each deletion. Return a cover or None."""
    old = None
    while True:
        step = analyze(record, cap)
        if old is not None and step.parameter > old:
            raise ArithmeticError("Parameter increased")
        if step.deletion is None:
            return step.cover
        old = step.parameter
        record = record.without(step.deletion)


def compile_lists(lists, edges):
    """Pristine M2 reduction from list 3-colouring. No external dependencies.

    Every blocked support except those for the constant has a projection
    (vertex, colour). If it can be omitted from a repair, that colour is
    removable from the list. The labels are for reduction/tests only.
    """
    palette = [tuple(sorted(set(v))) for v in lists]
    if not palette or any(len(v) not in (2, 3) or not set(v) <= {0, 1, 2} for v in palette):
        raise ValueError("Nonempty graph and lists of size 2 or 3 needed.")
    edges = list(edges)
    if any(not (0 <= i < j < len(palette)) for i, j in edges) or len(set(edges)) != len(edges):
        raise ValueError("Edges must be distinct pairs i < j.")
    one, gates = 'one', []
    project = {one: None}
    for i, choices in enumerate(palette):
        items = [(i, c) for c in choices]
        project.update((v, v) for v in items)
        if len(items) == 3:
            partial = ('partial', i)
            gates.append((items[0], items[1], partial))
            project[partial] = items[0]
            items = [partial, items[2]]
        gates.append((*items, one))
    for i, j in edges:
        for c in sorted(set(palette[i]) & set(palette[j])):
            flag = ('edge', i, j, c)
            gates.append(((i, c), (j, c), flag))
            project[flag] = (i, c)
    table = SimpleNamespace(one=one, gates=gates, count=len(project))
    record, blocked, _ = wire_gates(table)
    return record, {s: project[name] for s, name in blocked.items()}


def list_decision(lists, edges, choose=selector):
    """Conditional reduction. With a total polynomial selector this decides 3-COL.

    The default selector is partial. AboveCap propagates instead of producing
    a possibly wrong answer. Each call receives a fresh, complete compilation.
    """
    allowed = [set(lst) for lst in lists]
    edges = tuple(edges)
    while True:
        if any(not a for a in allowed):
            return False
        active = [i for i, a in enumerate(allowed) if len(a) > 1]
        local = {v: i for i, v in enumerate(active)}
        remaining, changed = [], False
        for i, j in edges:
            if len(allowed[i]) == len(allowed[j]) == 1:
                if allowed[i] == allowed[j]:
                    return False
            elif len(allowed[i]) == 1 or len(allowed[j]) == 1:
                s, t = (i, j) if len(allowed[i]) == 1 else (j, i)
                if allowed[s] & allowed[t]:
                    allowed[t] -= allowed[s]
                    changed = True
                    break
            else:
                remaining.append((local[i], local[j]))
        if changed:
            continue
        if not active:
            return True
        rec, project = compile_lists([allowed[v] for v in active], remaining)
        answer = project[choose(rec)]
        if answer is None:
            return False  # Every cover must use every positive copy of one.
        i, c = answer
        allowed[active[i]].remove(c)


def brute_mixed_tests():
    rr = Random(71)
    for n in range(1, 9):
        for _ in range(200):
            clauses = [tuple(rr.choice([-1, 1])*rr.randint(1, n)
                             for _ in range(rr.randint(1, 2)))
                       for _ in range(rr.randrange(2*n+1))]
            parity = [rr.randrange(1 << n) for _ in range(rr.randrange(5))]

            def good(z):
                return (all(any(((z >> (abs(l)-1)) & 1) == (l > 0) for l in c)
                            for c in clauses)
                        and not any((z & mask).bit_count() & 1 for mask in parity))

            z = mixed_sat(n, clauses, parity)
            assert (z is not None) == any(good(u) for u in range(1 << n))
            assert z is None or good(z)
    print("2-CNF + parity: 1600 truth-table comparisons passed.")


def graph_tests():
    colours = [(0, 1), (0, 2), (1, 2), (0, 1, 2)]
    num = 0
    for lists in product(colours, repeat=3):
        for bits in range(8):
            edges = [e for i, e in enumerate(combinations(range(3), 2)) if bits >> i & 1]
            possible = [a for a in product(*lists) if all(a[i] != a[j] for i, j in edges)]
            rec, mapping = compile_lists(lists, edges)
            step = analyze(rec, None)
            assert (step.cover is not None) == bool(possible)
            if possible:
                v, c = mapping[step.deletion]
                assert any(a[v] != c for a in possible)
            # Exercise the fresh-instance route. No asymptotic time claim
            # with cap=None. The programs use no colouring as input.
            assert list_decision(lists, edges, lambda r: selector(r, None)) == bool(possible)
            num += 1
    print("Fresh compilation: all", num, "labelled three-vertex list graphs passed.")
    for n in (4, 8, 24):
        edges = [(i, i+1) for i in range(n-1)]+[(0, n-1)]
        rec, _ = compile_lists([(0, 1)]*n, edges)
        first = analyze(rec, 0)
        cover = iterate(rec, 0)
        assert cover is not None
        print("Two colours, cycle", n, "ternary ports", first.triples, "parameter", first.parameter)
        rec, _ = compile_lists([(0, 1, 2)]*n, edges)
        try:
            analyze(rec, 0)
        except AboveCap as exc:
            assert f"p={2*n}," in str(exc)
            print("Three colours, cycle", n, str(exc))
        else:
            raise AssertionError("Unexpected parameter")


def ordered_cycle(n):
    """Repairable family with an exponential number of trials in mixed_sat."""
    if n < 3:
        raise ValueError("A simple cycle has at least three vertices.")
    edges = [(i, i+1) for i in range(n-1)]+[(0, n-1)]
    rec, _ = compile_lists([(0, 1, 2)]*n, edges)
    # First private owners for the first and third colours. All these
    # writers are disjoint, so they can be moved to the front of the reference.
    head = [rec.writers[8*v+i] for v in range(n) for i in (2, 7)]
    moved = set(head)
    return Record(head+[w for w in rec.order if w not in moved])


def clique_chain(copies):
    edges = [(4*j+i, 4*j+k) for j in range(copies)
             for i, k in combinations(range(4), 2)]
    edges += [(4*j+3, 4*j+4) for j in range(copies-1)]
    return compile_lists([(0, 1, 2)]*(4*copies), edges)[0]


def exponential_check():
    # Deliberately tiny. Do not run analyze(..., cap=None) on long chains or cycles.
    from math import comb
    for n in range(3, 9):
        stats = {}
        step = analyze(ordered_cycle(n), None, stats)
        lower = sum(comb(3*n, j) for j in range(1, n))
        assert stats["bits"] == stats["closures"] == 3*n
        assert stats["parity"] == n and stats["tried"] > lower
        assert step.cover is not None and step.parameter == 2*n
        print("Repairable cycle", n, "trials:", stats["tried"], "required minimum:", lower+1)
    for blocks in (1, 2):
        n = 4*blocks
        stats = {}
        step = analyze(clique_chain(blocks), None, stats)
        expected = sum(comb(3*n, j) for j in range(1, n+1))
        assert stats == {"bits": 3*n, "parity": n, "closures": 3*n, "tried": expected}
        assert step.cover is None and step.parameter == 2*(7*blocks-1)
        print("Clique chain:", blocks, "K4, combinations tested:", stats["tried"])


def repo_tests():
    from check_deletion import recordings, covers
    checked = {}
    counts = Counter()
    choices = steps = longest = 0
    for n in range(1, 6):
        for rec in recordings(n):
            covers_here = covers(rec)
            step = analyze(rec, 2)
            counts[step.parameter] += 1
            if covers_here:
                assert step.cover in covers_here
            else:
                assert step.cover is None
            if rec.conflict() is None:
                assert step.deletion is None
                nxt = None
            else:
                choices += 1
                assert step.deletion in rec.blocked
                assert not covers_here or any(step.deletion not in c for c in covers_here)
                nxt = tuple(w for w in rec.order if w != step.deletion)
            checked[rec.order] = (step.parameter, nxt, bool(covers_here))
    # Every smaller instance is in the enumeration, with the same ordering.
    for key in checked:
        length = 0
        while checked[key][1] is not None:
            k, nxt, ok = checked[key]
            assert checked[nxt][0] <= k and checked[nxt][2] == ok
            length += 1
            key = nxt
        steps += length
        longest = max(longest, length)
    print("Small references:", len(checked), "parameter histogram:", dict(sorted(counts.items())))
    print("Nonterminal:", choices, "deletions on all paths:", steps, "longest:", longest)
    assert len(checked) == 38721 and choices == 37315


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without -O.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--all-records', action='store_true', help='Check all records through five ports')
    args = parser.parse_args()
    brute_mixed_tests()
    graph_tests()
    exponential_check()
    if args.all_records:
        repo_tests()
