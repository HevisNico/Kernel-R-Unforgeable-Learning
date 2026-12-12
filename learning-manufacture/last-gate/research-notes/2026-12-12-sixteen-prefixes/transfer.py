"""Transfer by rewriting the coordinates fixed at the source. Python 3.10+.

Physical rows have two or three distinct nonnegative column IDs and sum to one.
Logical rows use nonzero signed literals, with -v denoting 1-x_v.
A certificate does not require a feasible source. Reported bits assume
that exactly one marked word has an extension.
"""
from collections import defaultdict, Counter, deque


def contract(rows):
    adj = defaultdict(list)
    vs = set()
    for row in rows:
        if len(row) not in (2, 3) or len(set(row)) != len(row):
            raise ValueError("Expected two or three distinct physical column IDs")
        vs.update(row)
        if len(row) == 2:
            a, b = row
            adj[a].append(b)
            adj[b].append(a)
    label = {}
    n = 0
    for v in sorted(vs):
        if v in label:
            continue
        n += 1
        label[v] = n
        stack = [v]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if b not in label:
                    label[b] = -label[a]
                    stack.append(b)
                elif label[b] != -label[a]:
                    raise ValueError("Odd cycle of complements")
    triples = sorted({tuple(sorted(label[v] for v in r)) for r in rows if len(r) == 3})
    return triples, label


def value(lit, x):
    return x[abs(lit)] ^ int(lit < 0)


def propagation(rows, pins):
    """Propagate units on rows without inferring additional equalities."""
    fixed = dict(pins)
    while True:
        before = len(fixed)
        for row in rows:
            free = [a for a in row if abs(a) not in fixed]
            need = 1 - sum(value(a, fixed) for a in row if abs(a) in fixed)
            if need < 0 or need > len(free):
                return None
            if free and need in (0, len(free)):
                for a in free:
                    b = int(need > 0) ^ int(a < 0)
                    if fixed.setdefault(abs(a), b) != b:
                        return None
        if before == len(fixed):
            return fixed


def projected(rows, fixed):
    """Preserve the contribution of the source-fixed terms to each row."""
    out = []
    for row in rows:
        lits = tuple(a for a in row if abs(a) in fixed)
        if lits:
            out.append((lits, sum(value(a, fixed) for a in lits)))
    return out


def perfect(graph):
    """Find a perfect matching using augmenting paths and blossom contraction."""
    n = len(graph)
    match = [-1] * n
    if n % 2:
        return None

    def augment(root):
        base = list(range(n))
        prev = [-1] * n
        outer = {root}
        q = deque([root])

        def ancestor(a, b):
            seen = set()
            while True:
                a = base[a]
                seen.add(a)
                if match[a] < 0:
                    break
                a = prev[match[a]]
            while base[b] not in seen:
                b = prev[match[base[b]]]
            return base[b]

        def path(v, child, top, flower):
            while base[v] != top:
                flower.update((base[v], base[match[v]]))
                prev[v] = child
                child = match[v]
                v = prev[child]

        while q:
            v = q.popleft()
            for w in graph[v]:
                if base[v] == base[w] or match[v] == w:
                    continue
                if w == root or (match[w] >= 0 and prev[match[w]] >= 0):
                    top = ancestor(v, w)
                    flower = set()
                    path(v, w, top, flower)
                    path(w, v, top, flower)
                    for j in range(n):
                        if base[j] in flower:
                            base[j] = top
                            if j not in outer:
                                outer.add(j)
                                q.append(j)
                elif prev[w] < 0:
                    prev[w] = v
                    if match[w] < 0:
                        t = w
                        while t >= 0:
                            a = prev[t]
                            nxt = match[a] if a >= 0 else -1
                            match[t] = a
                            if a >= 0:
                                match[a] = t
                            t = nxt
                        return True
                    outer.add(match[w])
                    q.append(match[w])
        return False

    for v in range(n):
        if match[v] < 0 and not augment(v):
            # A perfect matching would give an augmenting path from this
            # exposed root in the symmetric difference.
            return None
    return match


def simplify(eqs, pins):
    x = dict(pins)
    while True:
        start = len(x)
        rest = []
        for lits, need in eqs:
            unknown = [l for l in lits if abs(l) not in x]
            need -= sum(value(l, x) for l in lits if abs(l) in x)
            if not 0 <= need <= len(unknown):
                return None, None
            if unknown and need in (0, len(unknown)):
                for l in unknown:
                    b = int(need > 0) ^ int(l < 0)
                    if x.setdefault(abs(l), b) != b:
                        return None, None
            elif unknown:
                rest.append(tuple(unknown))
        if start == len(x):
            return rest, x


def degree_two(rest, pins):
    """Choose matching gadgets by the number and signs of occurrences."""
    occ = defaultdict(list)
    for i, row in enumerate(rest):
        for a in row:
            occ[abs(a)].append((i, a))
    graph = [set() for _ in rest]

    def vertex():
        graph.append(set())
        return len(graph) - 1

    def edge(i, j):
        graph[i].add(j)
        graph[j].add(i)

    optional = []
    decode = {}
    for v, entries in occ.items():
        (i, a) = entries[0]
        if len(entries) == 1:
            t = vertex()
            edge(i, t)
            optional.append(t)
        elif len(entries) == 2:
            j, b = entries[1]
            t = vertex()
            edge(i, t)
            if a == b:
                u = vertex()
                edge(t, u)
                edge(u, j)
            else:
                edge(t, j)
        else:
            raise ValueError("Residual degree above two")
        decode[v] = (i, t, a)
    if len(graph) % 2:
        optional.append(vertex())
    for i, u in enumerate(optional):
        for v in optional[:i]:
            edge(u, v)
    mate = perfect(graph)
    if mate is None:
        return None
    x = dict(pins)
    for v, (i, t, a) in decode.items():
        x[v] = int(mate[i] == t) ^ int(a < 0)
    return x


def verify(rows, mark, source, target, keep=()):
    if any(len({abs(a) for a in r}) != len(r) for r in rows):
        return False
    fixed = propagation(rows, {abs(mark): source ^ int(mark < 0)})
    if fixed is None or set(target) != set(fixed) or not set(target.values()) <= {0, 1}:
        return False
    if value(mark, target) != 1 - source:
        return False
    if any(abs(a) in fixed and fixed[abs(a)] != target[abs(a)] for a in keep):
        return False
    return all(sum(value(a, target) for a in ls) == d for ls, d in projected(rows, fixed))


def transfer(rows, mark, source, keep=(), limit=0):
    """Bound the initial high-degree variable count. None allows exponential search."""
    if any(len({abs(a) for a in r}) != len(r) for r in rows):
        return 'unsupported', None
    root = abs(mark)
    fixed = propagation(rows, {root: source ^ int(mark < 0)})
    if fixed is None:
        return 'refuted', None
    pins = {abs(a): fixed[abs(a)] for a in keep if abs(a) in fixed}
    if root in pins:
        return 'no_reset', None
    pins[root] = 1 - fixed[root]
    eqs = projected(rows, fixed)
    rest, partial = simplify(eqs, pins)
    if rest is None:
        return 'no_reset', None
    deg = Counter(abs(a) for r in rest for a in r)
    heavy = sorted(v for v in deg if deg[v] > 2)
    if limit is not None and len(heavy) > limit:
        return 'abstain', None
    stack = [partial]
    while stack:
        reduced, known = simplify(eqs, stack.pop())
        if reduced is None:
            continue
        counts = Counter(abs(a) for row in reduced for a in row)
        v = max(counts, key=counts.get, default=None)
        if v is not None and counts[v] > 2:
            stack.extend(({**known, v: 1}, {**known, v: 0}))
            continue
        result = degree_two(reduced, known)
        if result is not None:
            result = {**fixed, **result}
            if not verify(rows, mark, source, result, keep):
                raise ArithmeticError("Invalid rewrite certificate")
            return 'transfer', result
    return 'no_reset', None


def screen(rows, marks, limit=0):
    core, lab = contract(rows)
    ans = []
    for j, v in enumerate(marks):
        keep = [lab[u] for k, u in enumerate(marks) if k != j]
        hints = []
        for source in (0, 1):
            status, assignment = transfer(core, lab[v], source, keep, limit)
            if status in ('refuted', 'transfer'):
                hints.append(1 - source)
        ans.append(hints[0] if len(hints) == 1 else None)
    return ans


if __name__ == '__main__':
    import sys, json
    data = json.load(sys.stdin)
    print(json.dumps({'bits': screen(data['rows'], data['marks'], data.get('limit', 0))}))
