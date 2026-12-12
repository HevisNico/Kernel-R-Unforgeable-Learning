"""Public CNF to one full model and a proof that no other selector is possible."""
from collections import Counter, defaultdict
from peel import peel
from dimacs import read


class Unfinished(Exception):
    pass


def search(rows, budget, initial=()):
    """Return a model or a preorder split tree with unit-conflict leaves."""
    tree = []
    todo = [set(initial)]
    while todo:
        if budget[0] <= 0:
            raise Unfinished('search budget')
        budget[0] -= 1
        fixed = todo.pop()
        while True:
            before = len(fixed)
            pending = []
            for clause in rows:
                if any(x in fixed for x in clause):
                    continue
                free = [x for x in clause if -x not in fixed]
                if not free:
                    tree.append(0)
                    break
                if len(free) == 1:
                    fixed.add(free[0])
                else:
                    pending.append(free)
            else:
                if not pending:
                    return fixed, None
                if len(fixed) != before:
                    continue
                width = min(map(len, pending))
                cnt = Counter(abs(x) for c in pending if len(c) == width for x in c)
                var = min(cnt, key=lambda x: (-cnt[x], x))
                tree.append(var)
                todo.extend((fixed | {-var}, fixed | {var}))
                break
            break
    return None, tree


def leaf_groups(rows):
    # Equal closed neighborhoods, exactly one vertex outside the class.
    adj = defaultdict(set)
    by_var = defaultdict(list)
    for c in rows:
        names = {abs(t) for t in c}
        for v in names:
            adj[v].update(names)
            by_var[v].append(c)
    twins = defaultdict(list)
    for v, neighbors in adj.items():
        if v > 4:
            twins[frozenset(neighbors)].append(v)
    for names, inside in twins.items():
        outside = names.difference(inside)
        if len(outside) == 1 and len(inside) >= 2:
            local = {c for v in inside for c in by_var[v]}
            yield local, next(iter(outside))


def canonical(rows, port):
    # Signed literal colors are hints. Only exact equality of normalized
    # clauses and the marked variable permits a proof to be reused.
    names = {abs(t) for c in rows for t in c}
    colors = {s*v: int(v == port) for v in names for s in (-1, 1)}
    for _ in range(5):
        inbox = defaultdict(list)
        for c in rows:
            for t in c:
                inbox[t].append(tuple(sorted(colors[x] for x in c if t != x)))
        sig = {x: (col, colors[-x], tuple(sorted(inbox[x]))) for x, col in colors.items()}
        ids = {x: i for i, x in enumerate(sorted(set(sig.values())))}
        colors = {t: ids[v] for t, v in sig.items()}
        if len(ids) == len(colors):
            break
    order = sorted((max(colors[v], colors[-v]), min(colors[v], colors[-v]), v)
                   for v in names)
    code = [v if colors[v] > colors[-v] else -v for _, _, v in order]
    inv = {abs(v): i if v > 0 else -i for i, v in enumerate(code, 1)}
    norm = tuple(sorted(tuple(sorted(inv[abs(t)] if t > 0 else -inv[abs(t)]
                                    for t in c)) for c in rows))
    return (norm, abs(inv[port])), code


def mapped(x, code):
    return code[abs(x)-1] * (1 if x > 0 else -1)


def solve(n, clauses, cap=None):
    rows = {tuple(sorted(set(c))) for c in clauses if not any(-x in c for x in c)}
    fixed, core = peel(sorted(rows))
    fixed_autarky = fixed.copy()
    initial = len(rows)
    limit = max(1, initial) if cap is None else cap
    budget = [limit]
    cache, lemmas, remaining = {}, [], set(core)
    for local, port in leaf_groups(core):
        if not local <= remaining:
            continue
        key, code = canonical(local, port)
        if key not in cache:
            norm, p = key
            outcomes = [search(norm, budget, [lit]) for lit in (p, -p)]
            if sum(model is None for model, _ in outcomes) != 1:
                cache[key] = None
            else:
                win = int(outcomes[0][0] is None)
                model, tree = outcomes[win][0], outcomes[1-win][1]
                cache[key] = model, len(lemmas)
                lemmas.append(dict(rows=norm, unit=-p if win else p, tree=tree, maps=[]))
        if cache[key] is None:
            continue
        model, index = cache[key]
        lemma = lemmas[index]
        lemma['maps'].append(code)
        fixed.update(mapped(x, code) for x in model)
        remaining.difference_update(local)
        remaining.add((mapped(lemma['unit'], code),))
    reduced = sorted(remaining)
    model, _ = search(reduced, budget)
    if model is None:
        raise Unfinished('no satisfying witness')
    fixed.update(model)
    if any(-t in fixed for t in fixed):
        raise Unfinished('incompatible partial witnesses')
    full = [v if v in fixed else -v for v in range(1, n+1)]
    yes = set(full)
    if not all(any(t in yes for t in c) for c in clauses):
        raise Unfinished('failed full-model check')
    different = tuple(-x for x in full[:4])
    second, tree = search(reduced + [different], budget)
    if second is not None:
        raise Unfinished('alternative selector remains possible')
    stats = dict(removed=initial-len(core), assigned=len(fixed_autarky),
                 projected=len(reduced), shared_proofs=len(lemmas),
                 applications=sum(len(l['maps']) for l in lemmas),
                 nodes=limit-budget[0])
    cert = dict(model=''.join('1' if x > 0 else '0' for x in full),
                lemmas=lemmas, core=reduced, tree=tree)
    return cert, stats


if __name__ == '__main__':
    import argparse, json, os
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cnf')
    parser.add_argument('certificate')
    parser.add_argument('--nodes', type=int)
    args = parser.parse_args()
    if os.path.exists(args.certificate):
        parser.error('output already exists')
    try:
        proof, stats = solve(*read(args.cnf), cap=args.nodes)
    except Unfinished as exc:
        print('INCONCLUSIVE', exc)
        raise SystemExit(2)
    with open(args.certificate, 'x') as out:
        json.dump(proof, out, separators=(',', ':'))
    print('Candidate', int(proof['model'][:4][::-1], 2), stats)
