"""One safe deletion for a batch of 16 equal-length prefixes. Python 3.10+.

Inputs are DIMACS literals and tuples of 0/1 for variables 1..k in order.
Return a *list index*. A bounded failure is never interpreted as UNSAT.
"""
from itertools import combinations
from pathlib import Path
import json
import sys
_HERE = Path(__file__).resolve().parents[1]
sys.path[1:1] = [str(_HERE), str(_HERE / "transfer-width")]

def prepare(formula, prefixes):
    P = [tuple(p) for p in prefixes]
    if (len(P) != 16 or len(set(P)) != 16 or len(set(map(len, P))) != 1
            or any(t not in (0, 1) for p in P for t in p)):
        raise ValueError("need 16 distinct equal-length binary prefixes")
    F = []
    for c in formula:
        row = tuple(dict.fromkeys(c))
        if any(type(x) is not int or not x for x in row):
            raise ValueError("clauses need nonzero signed integers")
        if not any(-x in row for x in row):
            F.append(row)
    return F, P

def pins(p):
    return {i if b else -i for i, b in enumerate(p, 1)}

def reduce_cnf(F, L):
    return [tuple(x for x in c if -x not in L) for c in F
            if not any(x in L for x in c)]

def units(F, L):
    L = set(L)
    while True:
        if any(-x in L for x in L):
            return None, L
        reduced = reduce_cnf(F, L)
        if () in reduced:
            return None, L
        extra = {row[0] for row in reduced if len(row) == 1}
        if not extra:
            return reduced, L
        F, L = reduced, L | extra

def witness(F, P, L):
    """Complete any unconstrained bits with zero. Only use in-batch models."""
    L = set(L)
    if any(-i in L for i in L) or not all(L.intersection(c) for c in F):
        return None
    for j, p in enumerate(P):
        if pins(p) <= L:
            return dict(index=(j+1)%16, method="witness", live=j, literals=sorted(L))
    return None

def conflict_checker(F):
    """Reusable unit-conflict test. Occurrences are indexed once per branch."""
    occ = {}
    base = set()
    for i, c in enumerate(F):
        if not c:
            return lambda assumptions: True
        if len(c) == 1:
            base.add(c[0])
        for x in c:
            occ.setdefault(-x, []).append(i)
    def conflict(assumptions):
        known = base.union(assumptions)
        if any(-x in known for x in known):
            return True
        queue = list(known)
        for t in queue:
            for i in occ.get(t, ()):
                available = None
                for x in F[i]:
                    if -x not in known:
                        if available is not None:
                            break
                        available = x
                else:
                    if available is None:
                        return True
                    if available not in known:
                        known.add(available)
                        queue.append(available)
        return False
    return conflict

def lookahead(F, P, residuals, max_vars):
    """Try one extra variable in both directions. No recursive SAT calls."""
    for i, (H, L) in enumerate(residuals):
        if H is None:
            return dict(index=i, method="units")
        if not H:
            return witness(F, P, L)
    for i, (H, L) in enumerate(residuals):
        variables = sorted({abs(x) for c in H for x in c})
        conflict = conflict_checker(H)
        for v in variables[:max_vars]:
            if conflict({v}) and conflict({-v}):
                return dict(index=i, method="split", variable=v)
    return None

def private_cut(F, P, limit=5000):
    """Prove that a source has NO suffix private to it in this batch.

    For each alternative, some residual clause must be false on a private
    suffix. Branch only on which such clause. Depth <= 15. UNKNOWN on cap.
    """
    raw = [reduce_cnf(F, pins(p)) for p in P]
    sets = [{frozenset(c) for c in G} for G in raw]
    for i, source in enumerate(raw):
        choices = {j: [row for row in raw[j] if frozenset(row) not in sets[i]]
                   for j in range(16) if i != j}
        work = 0
        used = set()
        def visit(H, L, js):
            nonlocal work
            work += 1
            if work > limit:
                return False
            A, U = units(H, L)
            if A is None:
                return True
            if not js:
                return False
            best = None
            for j in js:
                options = [c for c in choices[j] if not U.intersection(c)]
                if best is None or len(options) < len(best):
                    best, chosen = options, j
            used.add(chosen)
            rest = tuple(j for j in js if j != chosen)
            return all(visit(A, U | {-x for x in c}, rest) for c in best)
        if visit(source, set(), tuple(choices)):
            return dict(index=i, method="cover", nodes=work,
                        targets=sorted(used), limit=limit)
    return None

def exact(F, P):
    """Complete fallback. Refute the first prefix or find a model below it."""
    stack = [(F, pins(P[0]))]
    nodes = 0
    while stack:
        H, L = stack.pop()
        nodes += 1
        H, L = units(H, L)
        if H is None:
            continue
        if not H:
            result = witness(F, P, L)
            if result is None:
                raise ArithmeticError("invalid model")
            result["search_nodes"] = nodes
            return result
        v = min(H, key=len)[0]
        stack.extend((H, L | {s}) for s in (-v, v))
    return dict(index=0, method="exhausted", search_nodes=nodes)

def public_repair(F, P):
    """Optional PR 63 repair. A failed trial is never a certificate."""
    if not F or not all(len(c)==3 for c in F):
        return None
    vs = sorted({abs(x) for c in F for x in c})
    if vs != list(range(1, len(vs)+1)):
        return None
    import global_checks as gc
    B, stats = gc.relation_blocks(F)
    if stats is None:
        return None
    word, block = gc.one_release(F, B)
    if word is None:
        return None
    L = {i if (word >> (i-1)) & 1 else -i for i in vs}
    # Fill absent prefix variables consistently when possible.
    for p in P:
        if not any(-x in L for x in pins(p)):
            result = witness(F, P, L | pins(p))
            if result:
                result.update(repair_blocks=len(B), released=block)
                return result
    return None

def packing(H):
    """Add implied clauses by tight disjoint demand packings.

    A demand is a disjunction. Buckets are cliques of pairwise incompatible
    literals. If k disjoint demands fit into k buckets, each bucket is used.
    """
    conflicts = {}
    demands = []
    for c in H:
        if len(c) == 2:
            a,b = c
            conflicts.setdefault(-a,set()).add(-b)
            conflicts.setdefault(-b,set()).add(-a)
        elif 3 <= len(c) <= 32:
            demands.append(tuple(sorted(c)))
    if not conflicts:
        return [], None
    score = lambda c: -sum(len(conflicts.get(x,())) for x in c)
    demands = sorted(set(demands),key=lambda c:(score(c), c))[:256]
    extra = set()
    for start in demands:
        if any(x not in conflicts for x in start):
            continue
        buckets = [{x} for x in start]
        covered = set(start)
        chosen = [start]
        for c in demands:
            if len(c) != len(start) or not covered.isdisjoint(c):
                continue
            # A greedy assignment suffices. Failure has no meaning.
            available = set(range(len(start)))
            assignment = []
            for x in c:
                j = next((j for j in sorted(available)
                          if buckets[j] <= conflicts.get(x,set())), None)
                if j is None:
                    break
                available.remove(j)
                assignment.append((x,j))
            if available:
                continue
            for x,j in assignment:
                buckets[j].add(x)
            chosen.append(c)
            covered.update(c)
            if len(chosen) > len(buckets):
                return [], dict(demands=chosen, cliques=[sorted(b) for b in buckets])
            if len(chosen) == len(buckets):
                extra.update(tuple(sorted(b)) for b in buckets)
    return sorted(extra-set(demands)), None

def layer_bound(H):
    """Infer a graph coloring lower bound from arbitrary residual CNF.

    Each non-binary clause must select a literal. Binary incompatibilities
    between different demands split their options into connected layers.
    The same layer cannot cover incompatible demands.
    """
    from color_floor import color_floor
    selected, owner = [], {}
    for c in H:
        if len(c) >= 3 and not any(l in owner for l in c):
            for l in c:
                owner[l] = len(selected)
            selected.append(c)
            if len(selected) == 128:
                break
    if not selected:
        return None
    adjacency = {x:set() for x in owner}
    links = {i:set() for i in range(len(selected))}
    for c in H:
        if len(c)!=2:
            continue
        x,y = -c[0], -c[1]
        if x in owner and y in owner and owner[x] != owner[y]:
            adjacency[x].add(y)
            adjacency[y].add(x)
            links[owner[x]].add(owner[y])
            links[owner[y]].add(owner[x])
    def parts(vertices, graph):
        todo=set(vertices)
        while todo:
            start=min(todo)
            q=[start]
            todo.remove(start)
            for x in q:
                fresh=sorted(todo & graph[x])
                todo.difference_update(fresh)
                q.extend(fresh)
            yield q
    for part in parts(links, links):
        layers = list(parts((l for i in part for l in selected[i]), adjacency))
        if len(layers)>=len(part):
            continue
        layer = {x:j for j,A in enumerate(layers) for x in A}
        graph = {i:set() for i in part}
        for i,j in combinations(part,2):
            if all(layer[x]!=layer[y] or y in adjacency[x]
                   for x in selected[i] for y in selected[j]):
                graph[i].add(j)
                graph[j].add(i)
        bound, proof = color_floor(graph)
        if bound>len(layers):
            return dict(layers=len(layers),required=bound,proof=proof)
    return None

def packed_probe(residuals, cap):
    for i, (H, L) in enumerate(residuals):
        extra, proof = packing(H)
        if proof:
            return dict(index=i,method="packing",proof=proof)
        layer = layer_bound(H)
        if layer:
            return dict(index=i,method="layers",proof=layer)
        if not extra:
            continue
        # A tight bucket has exactly one true literal. Subtract two such
        # equations with identical tails to get a signed equivalence.
        tail, eq = {}, set()
        for row in extra:
            for x in row:
                y = tail.setdefault(tuple(z for z in row if z != x), x)
                if x != y:
                    eq.update([(-x, y), (x, -y)])
        G = H + extra + sorted(eq)
        conflict = conflict_checker(G)
        if conflict(set()):
            return dict(index=i,method="tight_units",extra=len(extra))
        implied = []
        # Probe both sides. A one-sided conflict justifies the opposite unit.
        pool = sorted({abs(x) for c in G for x in c})
        for v in pool[:cap]:
            for t in (v,-v):
                if conflict({t}):
                    implied.append(-t)
        if implied and conflict(implied):
            return dict(index=i,method="tight_failed",extra=len(extra),
                        equivalence_clauses=len(eq),implied=implied)
    return None

def pair_probe(residuals, cap=96):
    """If a and b conflict, then under a infer not b. Repeat one level up."""
    for i, (H, _) in enumerate(residuals):
        if not H or min(map(len, H)) > 3:
            continue
        variables = sorted({abs(x) for c in H for x in c})[:cap]
        hit = conflict_checker(H)
        forced = set()
        for v in variables:
            for a in (v, -v):
                under = {a}
                for w in variables:
                    if w != v:
                        for b in (w,-w):
                            if hit({a,b}):
                                under.add(-b)
                if hit(under):
                    forced.add(-a)
            if hit(forced):
                return dict(index=i, method="pair", implied=sorted(forced))
    return None

def modular(residuals):
    """Collect necessary weight congruences from equal-scope clauses.
    This is only a relaxation. Consistency never implies satisfiability.
    """
    for i, (H, _) in enumerate(residuals):
        rows = {}
        for c in H:
            if len(c) <= 8:
                V = tuple(sorted(map(abs,c)))
                rows.setdefault(V,set()).add(tuple(sorted(-x for x in c if x<0)))
        for p in (2,3,5,7):
            pivots = {}
            n = 0
            for V, forbidden in rows.items():
                if 2*len(forbidden) < 1<<len(V):
                    continue
                residues = {j%p for j in range(len(V)+1)
                            for subset in combinations(V,j) if subset not in forbidden}
                if not residues:
                    return dict(index=i, method="empty_table", scope=V)
                if len(residues) != 1:
                    continue
                n += 1
                row, rhs = dict.fromkeys(V,1), residues.pop()
                while row:
                    x = min(row)
                    if x not in pivots:
                        pivots[x] = row,rhs
                        break
                    previous,r = pivots[x]
                    scale = row[x] * pow(previous[x],-1,p) % p
                    for y,b in previous.items():
                        row[y] = (row.get(y,0)-scale*b)%p
                        if not row[y]:
                            del row[y]
                    rhs = (rhs-scale*r)%p
                else:
                    if rhs:
                        return dict(index=i, method="modular", prime=p, equations=n)
    return None

def decide(formula, prefixes, *, complete=False, repair=True, probes=512,
           cover_limit=1000, packing_rule=True, project=True, pairs=True, mod=True):
    F, P = prepare(formula, prefixes)
    if probes < 0 or cover_limit < 0:
        raise ValueError("negative limit")
    if repair and len(F) >= 1000:
        result = public_repair(F, P)
        if result:
            return result
    residuals = [units(F, pins(p)) for p in P]
    out = lookahead(F, P, residuals, probes)
    if out:
        return out
    if cover_limit:
        out = private_cut(F, P, cover_limit)
        if out:
            return out
    if project and len(P[0]) == 4 and len(F) <= 10000:
        import choice63
        q = choice63.project(F)
        if q["delete_one"] is not None:
            return dict(index=P.index(batch()[q["delete_one"]]), method="projection",
                        eliminated=q["eliminated"])
    if packing_rule:
        out = packed_probe(residuals, probes)
        if out:
            return out
    if repair and len(F) < 1000:
        out = public_repair(F, P)
        if out:
            return out
    if mod:
        out = modular(residuals)
        if out:
            return out
    if pairs:
        out = pair_probe(residuals)
        if out:
            return out
    return exact(F, P) if complete else dict(index=None, method="unknown")

def safe_delete(formula, prefixes, *, complete=False):
    """Bounded mode returns None on abstention. Complete mode may be exponential."""
    return decide(formula, prefixes, complete=complete)["index"]

def batch():
    return [tuple(i>>b & 1 for b in range(4)) for i in range(16)]

def encode_exact_one(rows, marks):
    """Put the four specified column IDs first in DIMACS order."""
    labels = sorted({v for r in rows for v in r} - set(marks))
    ids = {x:i for i,x in enumerate(list(marks)+labels, 1)}
    F = []
    for r in rows:
        xs = tuple(ids[x] for x in r)
        F.append(xs)
        F.extend((-a, -b) for a,b in combinations(xs, 2))
    return F

def trim_sat(formula, n, *, complete=False, **options):
    """PR 63's 15-survivor self-reduction, with explicit abstentions."""
    formula = [tuple(c) for c in formula]
    if n < 0 or any(not 1 <= abs(v) <= n for c in formula for v in c):
        raise ValueError("invalid variable count")
    keep = [()]
    calls = exact_calls = 0
    for k in range(n):
        keep = [p+(b,) for p in keep for b in (0,1)]
        while len(keep) >= 16:
            calls += 1
            result = decide(formula, keep[:16], complete=complete, **options)
            if result["index"] is None:
                return dict(status="unknown", calls=calls, level=k+1)
            exact_calls += int("search_nodes" in result)
            del keep[result["index"]]
    for p in keep:
        L = pins(p)
        if all(L.intersection(c) for c in formula):
            return dict(status="sat", word=p, calls=calls, exact_calls=exact_calls)
    return dict(status="unsat", calls=calls, exact_calls=exact_calls)

if __name__ == "__main__":
    import argparse
    import choice63
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf")
    parser.add_argument("--complete", action="store_true")
    parser.add_argument("--prefixes", help="JSON file of 16 bit arrays (default: all four-bit prefixes)")
    args = parser.parse_args()
    pref = json.loads(Path(args.prefixes).read_text()) if args.prefixes else batch()
    print(json.dumps(decide(choice63.dimacs(args.cnf), pref, complete=args.complete)))
