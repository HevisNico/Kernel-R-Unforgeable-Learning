"""Recompute the finite projection in NumPy. Uses no generator or planted word."""
import sys
import itertools
from collections import Counter
import numpy as np


def require(test, reason):
    if not test:
        raise ValueError(reason)


def a5():
    # Select permutations by cycle parity. Compose by array lookup.
    group = []
    for p in itertools.permutations(range(5)):
        unseen = set(range(5))
        cycles = 0
        while unseen:
            cycles += 1
            j = min(unseen)
            while j in unseen:
                unseen.remove(j)
                j = p[j]
        if cycles % 2:
            group.append(p)
    g = np.array(group)
    return np.array([[group.index(tuple(g[i, b])) for b in g] for i in range(60)], dtype=np.uint8)


M = a5()
INV = np.argmin(M, axis=1).astype(np.uint8)


def parse(public):
    with open(public) as f:
        n, m = map(int, f.readline().split())
        rows = [list(map(int, row.split())) for row in f]
    require(30 <= n <= 59 and m == len(rows) == 100*n*n, 'wrong host size')
    for row in rows:
        require(len(row)==10 and len(set(row[:-1])) == 9
                and all(0<=v<n for v in row[:-1]) and 0<=row[-1]<60, 'malformed row')
    return n, rows


def divide(result, left, right):
    # Solve left * X * right = result by stripping one factor at a time.
    for a in left:
        result = M[INV[a], result]
    for b in reversed(right):
        result = M[result, INV[b]]
    return result


def instructions(rows, n, pin, start, steps):
    known = set(start) | {pin}
    for x, i, p, j, q, k in steps:
        require(0<=x<n and x not in known and 0<=i<len(rows), 'bad step')
        a = [v for v in rows[i][:-1] if v!=pin]
        if k:
            require(0<=j<len(rows) and k>0, 'bad row reference')
            b = [v for v in rows[j][:-1] if v!=pin]
            require(0<=p<=len(a)-k and 0<=q<=len(b)-k and a[p:p+k]==b[q:q+k],
                    'mismatched block')
            if x in b[:q]+b[q+k:]:
                a, b, i, j, p, q = b, a, j, i, q, p
            require(set(b[:q]+b[q+k:]) <= known, 'unknown in reference row')
            ref = rows[j][-1], b[:q], b[q+k:]
            a = a[:p]+[-1]+a[p+k:]
        else:
            require((p,j,q)==(-1,-1,-1), 'invalid direct step')
            ref = None
        require(a.count(x)==1 and set(a) <= known | {x,-1}, 'unresolved factor')
        pos = a.index(x)
        yield x, ref, (rows[i][-1], a[:pos], a[pos+1:])
        known.add(x)
    require(len(known)==n, 'incomplete reconstruction')


def verify_word(z, rows):
    subgroup = {0}
    while True:
        enlarged = subgroup | {int(M[a,b]) for a in subgroup for b in z}
        if enlarged == subgroup:
            break
        subgroup = enlarged
    if len(subgroup) != 60 or z.count(0)!=1:
        return False
    for row in rows:
        y = 0
        for i in row[:-1]:
            y = M[y,z[i]]
        if y != row[-1]:
            return False
    return True


def test(rows, n, pin, start, steps):
    ops = list(instructions(rows, n, pin, start, steps))
    total = 59**len(start)
    models = []
    for lo in range(0, total, 220000):
        idx = np.arange(lo, min(total,lo+220000))
        z = {pin:np.zeros(len(idx), dtype=np.uint8)}
        for v in start:
            z[v] = ((idx % 59)+1).astype(np.uint8)
            idx //= 59
        good = np.ones(len(idx), dtype=bool)

        def unknown(op):
            target, left, right = op
            return divide(target, [z[t] for t in left], [z[t] for t in right])

        for x, ref, row in ops:
            if ref:
                z[-1] = unknown(ref)
            z[x] = np.broadcast_to(unknown(row), idx.shape)
            good &= z[x] != 0
        live = np.flatnonzero(good)
        for row in rows[:20]:
            if len(live) < 10:
                break
            y = 0
            for i in row[:-1]:
                y = M[y, z[i][live]]
            live = live[y==row[-1]]
        for k in live:
            candidate = [int(z[i][k]) for i in range(n)]
            if verify_word(candidate, rows):
                models.append(candidate)
    return models


def replay(public, path):
    n, rows = parse(public)
    done, found, guessed, counts = set(), [], 0, Counter()
    with open(path) as f:
        lines = iter(f.read().splitlines())
        for header in lines:
            if header.startswith('total '):
                require(header == f'total {len(found)} unresolved 0' and next(lines,None) is None,
                        'inconsistent totals')
                break
            label, p, mask = header.split()
            p, mask = int(p), int(mask)
            require(label=='plan' and 0<=p<n and p not in done and 0<mask<1<<n
                    and not (mask>>p)&1 and mask.bit_count()<=4, 'invalid plan')
            start = [i for i in range(n) if (mask>>i)&1]
            steps = []
            for _ in range(n-1-len(start)):
                name, *data = next(lines).split()
                require(name=='step' and len(data)==6, 'missing step')
                steps.append(tuple(map(int,data)))
            candidates = test(rows, n, p, start, steps)
            for z in candidates:
                require(next(lines)=='word '+' '.join(map(str,z)), 'word mismatch')
            trials = 59**len(start)
            require(next(lines)==f'pin {p} seed {mask} guesses {trials} solutions {len(candidates)}',
                    'wrong pin count')
            counts[len(start)] += 1
            done.add(p)
            found.extend(candidates)
            guessed += trials
        else:
            raise ValueError('missing final count')
    require(done==set(range(n)), 'unexamined identity location')
    print('Verified', len(done), 'pins, seed sizes', dict(sorted(counts.items())),
          'guesses', guessed, 'eligible words', len(found))
    for z in found:
        print('Identity at zero-based index', z.index(0), 'word', *z)
    return found


if __name__ == '__main__':
    replay(*sys.argv[1:])
