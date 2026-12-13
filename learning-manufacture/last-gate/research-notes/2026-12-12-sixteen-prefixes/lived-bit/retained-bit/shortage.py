"""Public one-bit exclusions from a failed matching, before ordinary choice.

Run alongside the opening-reader directory on PR 66. No change to reader.py.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'opening-reader'))
sys.path.insert(1, str(Path(__file__).resolve().parents[2] / 'abstentions'))
from color_floor import color_floor
from relations import row_graph, find_collision, verify_collision
from affine import guards
from ports import project
from reader import Work, choose, exact_one, public_rows, small_steps


@dataclass(frozen=True)
class Shortage:
    trigger: int
    rows: tuple
    method: str
    cuts: tuple


def matching(neighbors):
    """Match every row or return the rows reachable from a failed augmentation."""
    owner, chosen = {}, {}
    for start in range(len(neighbors)):
        todo = deque([start])
        seen, pred = {start}, {}
        found = False
        while todo and not found:
            r = todo.popleft()
            for c in neighbors[r]:
                if c in pred:
                    continue
                pred[c] = r
                if c not in owner:
                    found = True
                    while True:
                        u = pred[c]
                        owner[c] = u
                        prev = chosen.get(u)
                        chosen[u] = c
                        if prev is None:
                            break
                        c = prev
                    break
                if owner[c] not in seen:
                    seen.add(owner[c])
                    todo.append(owner[c])
        if not found:
            return None, tuple(sorted(seen))
    return tuple(chosen[i] for i in range(len(neighbors))), ()


def clauses_of(bad):
    """Retain ordinary clauses only. Ignoring affine guards weakens the test."""
    def literal(r):
        return (r.bit_length()-1) * (-1 if r & 1 else 1)
    return frozenset(frozenset(map(literal, cube)) for cube in bad
                     if all((r >> 1).bit_count() == 1 for r in cube))


def clashes(clauses, options):
    graph = {x: {-x} for x in options}
    for c in clauses:
        if len(c) == 2:
            a, b = c
            if -a in graph and -b in graph:
                graph[-a].add(-b)
                graph[-b].add(-a)
    return graph


def contradiction(rows, graph):
    """Can every option of some row be refuted by single-option propagation?"""
    def fail(x):
        excluded = set(graph[x])
        while True:
            size = len(excluded)
            for row in rows:
                remain = set(row) - excluded
                if not remain:
                    return True
                if len(remain) == 1:
                    excluded.update(graph[next(iter(remain))])
            if len(excluded) == size:
                return False
    return any(all(fail(x) for x in row) for row in rows)


def test_tuples(rows, graph):
    return not any(all(b not in graph[a] for a, b in combinations(word, 2))
                   for word in product(*rows))


def color_obstruction(rows, graph):
    """Reuse the PR's color_floor on all rows, with no row-count cutoff."""
    edges, count = row_graph(rows, graph)
    if count >= len(rows):
        return False
    floor, _ = color_floor(edges)
    return floor > count


def verify(clauses, proof):
    """Check links, covers and the terminal contradiction without matching."""
    rows, t = proof.rows, proof.trigger
    options = set()
    if not t or not rows:
        return False
    for row in rows:
        if not row or t in row or -t in row or not options.isdisjoint(row):
            return False
        if frozenset((*row, -t)) not in clauses:
            return False
        options.update(row)
    graph = clashes(clauses, options)
    if proof.method == 'equality':
        return verify_collision(rows, graph, proof.cuts)
    if proof.method == 'colors':
        return color_obstruction(rows, graph)
    if proof.method == 'table':
        return prod(map(len, rows)) <= len(clauses) and test_tuples(rows, graph)
    for x, y, indices, classes in proof.cuts:
        if x == y == 0:
            omitted = set()
        elif x in options and y in options:
            omitted = graph[x] | graph[y]
        else:
            return False
        if len(set(indices)) != len(indices) or len(indices) <= len(classes):
            return False
        if not all(0 <= i < len(rows) for i in indices):
            return False
        used = {u for i in indices for u in rows[i]} - omitted
        for group in classes:
            if not group or len(set(group)) != len(group) or not used.issuperset(group):
                return False
            for a, b in combinations(group, 2):
                if a != -b and frozenset((-a, -b)) not in clauses:
                    return False
            used.difference_update(group)
        if used:
            return False
        if x == y == 0:
            return True
        graph[x].add(y)
        graph[y].add(x)
    return contradiction(rows, graph)


def deficient(rows, clash):
    """Split disjoint options into cliques and look for a deficient subset."""
    # A heuristic for general inputs. Exact when incompatibility is a union
    # of cliques. Splitting a clique may miss a proof, never create one.
    parts, place = [], {}
    for row in rows:
        for x in row:
            possible = sorted({place[y] for y in clash[x] if y in place})
            c = next((i for i in possible if parts[i] <= clash[x]), len(parts))
            if c == len(parts):
                parts.append(set())
            place[x] = c
            parts[c].add(x)
    edges = [tuple(sorted({place[x] for x in row})) for row in rows]
    _, cut = matching(edges)
    if not cut:
        return None
    selected = tuple(rows[i] for i in cut)
    # Discard unused options, even inside a selected class.
    used = {x for row in selected for x in row}
    groups = tuple(tuple(sorted(part & used)) for part in parts if part & used)
    return cut, groups


def screen(rows, graph, budget):
    direct = deficient(rows, graph)
    if direct is not None:
        return 'matching', ((0, 0, *direct),)
    if color_obstruction(rows, graph):
        return 'colors', ()
    # Condition on two potential writes. Inspect only other rows hit by
    # both, before adding any consequences from this pass.
    which = {x: i for i, row in enumerate(rows) for x in row}
    hit = {x: {which[y] for y in graph[x] if y in which} for x in which}
    cuts = []
    for x, y in combinations(which, 2):
        if which[x] == which[y] or y in graph[x]:
            continue
        indices = sorted((hit[x] & hit[y]) - {which[x], which[y]})
        if not indices:
            continue
        unusable = graph[x] | graph[y]
        sub = [tuple(a for a in rows[i] if a not in unusable) for i in indices]
        result = deficient(sub, graph)
        if result is not None:
            cut, groups = result
            cuts.append((x, y, tuple(indices[j] for j in cut), groups))
    extended = {u: set(graph[u]) for u in which}
    for x, y, _, _ in cuts:
        extended[x].add(y)
        extended[y].add(x)
    if contradiction(rows, extended):
        return 'propagation', tuple(cuts)
    # A fixed local obstruction cannot be amplified forever by repetition.
    # Limit the *entire* option product to the number of input guards.
    if prod(map(len, rows)) <= budget and test_tuples(rows, graph):
        return 'table', ()
    return None


def exclusions(clauses, *, relations=False):
    """Every returned trigger must be false in every solution."""
    clash, candidates = defaultdict(set), defaultdict(list)
    for c in clauses:
        if len(c) == 2:
            a, b = c
            clash[-a].add(-b)
            clash[-b].add(-a)
        if len(c) >= 3:
            for x in c:
                candidates[-x].append(c)
    cache, out = {}, []
    for t, family in sorted(candidates.items()):
        if len(family) < 2:
            continue
        seen, rows = set(), []
        for row in sorted((tuple(sorted(c - {-t})) for c in family),
                          key=lambda a: (len(a), a)):
            if seen.isdisjoint(row):
                seen.update(row)
                rows.append(row)
                for x in row:
                    clash[x].add(-x)
        if len(rows) < 2:
            continue
        key = tuple(rows)
        if key not in cache:
            cache[key] = screen(key, clash, len(clauses))
            if relations and cache[key] is None:
                cert = find_collision(key, clash)
                if cert is not None:
                    cache[key] = 'equality', cert
        if cache[key] is not None:
            proof = Shortage(t, key, *cache[key])
            if not verify(clauses, proof):
                raise ArithmeticError('Unverified shortage')
            out.append(proof)
    return out


def retained(bad, work, trace, relations):
    """Shrink private chains for this check alone. Keep the old path on a miss."""
    scratch = set(bad)
    tmp = Work()
    while scratch and all(len(c) > 1 for c in scratch):
        start = tmp.projected
        small_steps(scratch, tmp)
        if tmp.projected == start:
            break
    proofs = exclusions(clauses_of(scratch), relations=relations)
    if not proofs:
        return choose(bad, work)
    trace.extend(proofs)
    work.projected += tmp.projected
    return choose(scratch | guards([(-p.trigger,) for p in proofs]), work)


def marked(clauses, mark=1, work=None, trace=None, *, relations=False):
    """Return one live marked value when a satisfying assignment exists."""
    return retained(guards(clauses, mark), work if work is not None else Work(),
                    trace if trace is not None else [], relations)


def read(lessons, delete, opening, work=None, trace=None, *, relations=False):
    """The same public M2 contract as opening-reader/read. No SAT input here."""
    w = work if work is not None else Work()
    n, rows = public_rows(lessons, delete, opening)
    clauses = project(n, rows)
    if clauses is None:
        return exact_one(n, rows, w)
    w.inputs, w.clauses = n, len(clauses)
    return retained(guards(clauses), w, trace if trace is not None else [], relations)
