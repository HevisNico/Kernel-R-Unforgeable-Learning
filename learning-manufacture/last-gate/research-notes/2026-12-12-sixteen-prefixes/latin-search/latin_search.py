"""Exact search for a full Latin array of gated parities. Python 3.10+.

Input A[i][j] = (k,p,q) is the edge of control i at left vertex j.
Indices start at zero. Each row of A is a perfect matching.
"""
from collections import Counter, deque
from itertools import product
import json
import sys


def separation(A):
    n = len(A)
    if n == 0:
        raise ValueError("empty array")
    left = [0]*n
    right = [0]*n
    seen = [set() for _ in range(n)]
    for i, row in enumerate(A):
        if len(row) != n or {a[0] for a in row} != set(range(n)):
            raise ValueError("control does not specify a perfect matching")
        for j, (k, p, q) in enumerate(row):
            if k in seen[j] or p not in (0, 1) or q not in (0, 1):
                raise ValueError("repeated cell or invalid bit")
            seen[j].add(k)
            left[j] |= p << i
            right[k] |= p << i
    return min((a ^ b).bit_count() for a in left for b in right)


def verifies(A, word):
    if word is None:
        return False
    x, y, z = word
    return (len(x) == len(y) == len(z) == len(A)
            and all(b in (0, 1) for v in word for b in v)
            and all(x[i] == p or y[j] ^ z[k] == q
                    for i, row in enumerate(A)
                    for j, (k, p, q) in enumerate(row)))


def scan(A, controls, pins):
    """Return a conflicting walk, or free components and endpoint labels."""
    n = len(A)
    adj = [[] for _ in range(2*n)]
    for i, x in controls.items():
        for j, (k, p, q) in enumerate(A[i]):
            if x != p:
                adj[j].append((n+k, i, q))
                adj[n+k].append((j, i, q))
    label, parent = {}, {}
    free = []

    def path(v):
        walk = []
        while v in parent:
            v, i = parent[v]
            walk.append(i)
        return walk

    # Start any pinned component at one of its pins.
    for a in [*pins, *range(2*n)]:
        if a in label:
            continue
        label[a] = pins.get(a, 0)
        queue = deque([a])
        comp = []
        while queue:
            u = queue.popleft()
            comp.append(u)
            if u in pins and pins[u] != label[u]:
                return path(u), None, None
            for v, i, q in adj[u]:
                wanted = label[u] ^ q
                if v not in label:
                    label[v] = wanted
                    parent[v] = (u, i)
                    queue.append(v)
                elif label[v] != wanted:
                    return path(u) + [i] + path(v), None, None
        if a not in pins:
            free.append(comp)
    return None, free, label


def small_conflict(A, fixed, pins, trial, candidates):
    """Minimize a failed trial, then exhaust this set if its size is logarithmic."""
    remaining = set(candidates)
    for i in candidates:
        sub = fixed | {j:trial[j] for j in remaining if j != i}
        if scan(A,sub,pins)[0] is not None:
            remaining.remove(i)
    keys = sorted(remaining)
    if len(keys) <= len(A).bit_length()-1:
        for x in product((0,1), repeat=len(keys)):
            if scan(A, fixed | dict(zip(keys,x)), pins)[0] is None:
                break
        else:
            return keys, True
    return keys, False


def solve(A, stats=None, *, screen=True):
    """Return (x,y,z) or None. No timeout or randomized subroutine."""
    n = len(A)
    d = separation(A)
    st = Counter() if stats is None else stats
    reverse = [[None]*n for _ in A]
    for i, row in enumerate(A):
        for j, (k, p, _) in enumerate(row):
            reverse[i][k] = (j, p)

    def done(controls, label):
        word = ([controls[i] for i in range(n)],
                [label[i] for i in range(n)], [label[i+n] for i in range(n)])
        if not verifies(A, word):
            raise ArithmeticError("invalid output")
        return word

    if not d:
        # A separate, exponential fallback outside the separation theorem.
        for x in product((0, 1), repeat=n):
            st["fallback"] += 1
            controls = dict(enumerate(x))
            conflict, _, labels = scan(A, controls, {})
            if conflict is None:
                return done(controls, labels)
        return None

    # Stack entries carry only decisions. Components are recomputed by BFS.
    todo = [({}, {}, 0)]
    while todo:
        fixed, pins, depth = todo.pop()
        st["nodes"] += 1
        st["depth"] = max(st["depth"], depth)
        conflict, free, label = scan(A, fixed, pins)
        if conflict is not None:
            st["pruned"] += 1
            continue
        m = len(free)
        if m == 0:
            allbits = fixed.copy()
            for i, row in enumerate(A):
                needs = {p for j, (k, p, q) in enumerate(row)
                         if label[j] ^ label[n+k] != q}
                if len(needs) > 1 or (i in fixed and needs and fixed[i] not in needs):
                    break
                allbits.setdefault(i, next(iter(needs), 0))
            else:
                return done(allbits, label)
            continue

        single = [c[0] for c in free if len(c) == 1]
        if 2*len(single) >= m:
            st["single"] += 1
            trial = fixed.copy()
            for i in range(n):
                if i not in fixed:
                    ones = sum(A[i][u][1] if u < n else reverse[i][u-n][1]
                               for u in single)
                    trial[i] = int(2*ones >= len(single))
            walk, _, lab = scan(A, trial, pins)
            if walk is None:
                return done(trial, lab)
            candidates = sorted(set(walk) - fixed.keys())
            assert candidates and len(walk)*d <= 24*n
            st["conflicts"] += 1
            st["walk"] = max(st["walk"], len(walk))
            if screen:
                candidates, closed = small_conflict(A, fixed, pins, trial, candidates)
                if closed:
                    st["closed"] += 1
                    continue
            for i in reversed(candidates):
                x = 1-trial[i]
                touched = sum((A[i][u][1] if u < n else reverse[i][u-n][1]) != x
                              for u in single)
                assert 4*touched >= m
                todo.append((fixed | {i:x}, pins, depth+1))
            continue

        biggest = max(free, key=len)
        if 4*len(biggest) >= d:
            st["pin"] += 1
            for bit in (1, 0):
                todo.append((fixed, pins | {biggest[0]:bit}, depth+1))
            continue

        # A nontrivial free component has a vertex on each side.
        owner = {u:a for a, c in enumerate(free) for u in c}
        pairs = [(a, next(u for u in c if u < n),
                  next(u for u in c if u >= n)-n)
                 for a, c in enumerate(free) if len(c) > 1]
        count = len(pairs)
        assert count*2 > m
        best = None
        for i in range(n):
            if i in fixed:
                continue
            hits = [0, 0]
            outside = different = 0
            for a, j, k in pairs:
                z, p, _ = A[i][j]
                y, r = reverse[i][k]
                if owner.get(n+z) == a or owner.get(y) == a:
                    continue
                outside += 1
                different += int(p != r)
                for x in (0, 1):
                    hits[x] += int(x != p or x != r)
            if 2*outside >= count:
                candidate = (different, min(hits), max(hits), i)
                best = candidate if best is None else max(best, candidate)
        assert best is not None
        different, small, big, i = best
        assert 2*n*different >= d*count and 4*big >= count and small >= different
        st["mixed"] += 1
        for x in (1, 0):
            todo.append((fixed | {i:x}, pins, depth+1))
    return None


if __name__ == "__main__":
    array = json.load(sys.stdin)
    counts = Counter()
    result = solve(array, counts)
    print(json.dumps({"separation":separation(array), "word":result, "stats":counts}))
