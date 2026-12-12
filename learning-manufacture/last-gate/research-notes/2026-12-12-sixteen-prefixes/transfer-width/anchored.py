"""Fixed-support transfers for signed logical exact-one triples.

Python 3.10+ and the standard library only. Signed literal -v denotes 1-x[v].
Assignments are dictionaries. Row and clause indices are zero-based.
"""
from collections import Counter


def lit(l, x):
    return x[abs(l)] ^ (l < 0)


def bad(rows, x):
    return {i for i, r in enumerate(rows) if sum(lit(l, x) for l in r) != 1}


def true(c, x):
    return any(lit(l, x) for l in c)


def sample_space(vs):
    """Uniform affine Boolean functions on distinct binary labels."""
    vs = sorted(vs)
    q = 1 << (len(vs) - 1).bit_length()
    return [{v: b ^ ((a & i).bit_count() & 1) for i, v in enumerate(vs)}
            for a in range(q) for b in (0, 1)]


def compile_formula(formula, repeats=1, k=None):
    """Return the public structured instance and its polynomial construction data."""
    f = [tuple(c) for c in formula]
    if not f or any(len(c) != 3 or 0 in c or len(set(map(abs, c))) != 3 for c in f):
        raise ValueError("use nonempty E3-CNF on three distinct variables per clause")
    vs = sorted({abs(l) for c in f for l in c})
    space = sample_space(vs)
    alpha = min(space, key=lambda a: sum(not true(c, a) for c in f))
    if k is None:
        k = 25 * len(space) * repeats + 1
    if k < 3 or not k % 2:
        raise ValueError("use an odd cycle of length at least three")
    mark = max(vs) + 1
    top = mark
    blocks, rows = [], []
    for c in f:
        start = len(rows)
        x, y, z = c
        aux = tuple(range(top + 1, top + 5))
        top += 4
        a, b, u, v = aux
        gate = None
        if not true(c, alpha):
            top += 1
            gate = top
            rows.append((-mark, x, -gate))
            x = gate
        rows.extend([(x, a, b), (-y, a, u), (-z, b, v)])
        blocks.append((c, gate, aux, start, len(rows) - start))
    s = len(rows)
    cycle = list(range(top + 1, top + k + 1))
    rows += [(mark, i, j) for i, j in zip(cycle, cycle[1:] + cycle[:1])]
    return dict(f=f, vs=vs, space=space, alpha=alpha, k=k, m=mark,
                blocks=blocks, rows=rows, s=s, cycle=cycle)


def extend_block(block, x, target, failed=None):
    """Fill private bits. If the effective clause is false, lose any one chosen row."""
    c, gate, aux, start, d = block
    first, second, third = (lit(l, x) for l in c)
    a, b, u, v = aux
    if gate is not None:
        first += 1 - target
        if first > 1:
            raise ValueError("off mode expects the chosen anchor")
        if failed == 0:
            first = 1
        x[gate] = first
        failed = None if failed is None else failed - 1
    if first:
        x[a] = x[b] = 0
    elif second or third:
        x[a], x[b] = second, 1 - second
    else:
        if failed not in (0, 1, 2):
            raise ValueError("a false clause needs a local row to sacrifice")
        x[a], x[b] = int(failed == 1), int(failed == 2)
    x[u] = max(0, second - x[a])
    x[v] = max(0, third - x[b])


def probe(inst, i):
    x = dict(inst["alpha"])
    x[inst["m"]] = 0
    for block in inst["blocks"]:
        extend_block(block, x, 0)
    k = inst["k"]
    for t in range(k):
        x[inst["cycle"][(i + 1 + t) % k]] = t % 2
    return x


def realize(inst, words):
    """Compile K formula assignments into a transfer table and fixed supports."""
    k, s = inst["k"], inst["s"]
    if len(words) != k:
        raise ValueError("one word per possible first cycle defect is required")
    losses = Counter()
    table = []
    supports = [set() for _ in inst["rows"]]
    for i, word in enumerate(words):
        y = dict(word)
        y[inst["m"]] = 1
        y.update(dict.fromkeys(inst["cycle"], 0))
        for j, block in enumerate(inst["blocks"]):
            c, gate, aux, start, d = block
            fault = None
            if not true(c, y):
                fault = losses[j] % d
                losses[j] += 1
                supports[start + fault].add(s + i)
            extend_block(block, y, 1, fault)
        table.append(y)
    return table, supports


def at_threshold(inst):
    """Explicit construction at ceil(K/25), for K = 25 Q L + 1."""
    pool = inst["space"] * 24 + [inst["alpha"]] * len(inst["space"])
    count, rem = divmod(inst["k"] - 1, len(pool))
    if rem:
        raise ValueError("the threshold construction uses K = 25 Q L + 1")
    return realize(inst, pool * count + [inst["alpha"]])


def evaluate(inst, table, x):
    if x[inst["m"]]:
        return dict(table[0])
    i = min(bad(inst["rows"][inst["s"]:], x))
    return dict(table[i])
