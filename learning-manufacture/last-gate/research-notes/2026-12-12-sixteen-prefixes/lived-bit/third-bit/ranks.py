"""Check the rank restriction and the exact-weight escape. Python 3.10+."""
from itertools import product
from random import Random


def size(p, level):
    return ((1 << (level+1))-1)*p*p


def graph_masks(p, t):
    return [tuple(x*p+sum(c*x**i for i, c in enumerate(coeff)) % p for x in range(p))
            for coeff in product(range(p), repeat=t)]


def rec(x, p, graphs, level):

    def leaf(block):
        return any(all(block[i] for i in g) for g in graphs)

    if not level:
        return int(leaf(x))
    m = size(p, level-1)
    return int(rec(x[:m], p, graphs, level-1)+rec(x[m:2*m], p, graphs, level-1)
               + leaf(x[2*m:]) >= 2)


def restriction(p, q, j):
    # First m coordinates stay live, 0/1 are pinned, None are free.
    assert 0 <= j <= q < p
    m, n = size(p, j), size(p, q)
    layout = ['x']*m+[None]*(n-m)

    def kill(start, level):
        # Force the base leaf and recursively the first child to zero.
        base = start + size(p, level)-p*p
        layout[base:base+p] = [0]*p
        if level:
            kill(start, level-1)

    for level in range(j, q):
        s = size(p, level)
        kill(s, level)
        for i in range(p):
            layout[2*s+i*p] = 1
    assert layout.count(None) >= ((1 << (q-j))-1)*m
    assert layout.count(1) == (q-j)*p
    return layout


def lift(layout, word, keys):
    # keys are labels indexed by rank relative to the number of fixed ones.
    m = len(word)
    assert layout[:m] == ['x']*m
    by_label = {}
    for d, key in enumerate(keys):
        by_label.setdefault(key, []).append(d)
    ids = max(by_label.values(), key=len)
    assert len(ids) >= m+1
    ids = ids[:m+1]
    fill = [d-i for i, d in enumerate(ids)]
    assert fill == sorted(fill) and 0 <= fill[0] <= fill[-1] <= layout.count(None)
    y = list(word)+layout[m:]
    live = fill[sum(word)]
    for k in range(m, len(y)):
        if y[k] is None:
            y[k] = int(live > 0)
            live -= y[k]
    rank = sum(y)-layout.count(1)
    assert rank == ids[sum(word)]
    assert keys[rank] == keys[ids[0]]
    return y


def exhaustive():
    p, q, j = 2, 1, 0
    m = size(p, j)
    layout, graphs = restriction(p, q, j), graph_masks(p, 1)
    count = 0
    for keys in product([0, 1], repeat=2*m+1):
        values = {}
        for x in product([0, 1], repeat=m):
            y = lift(layout, x, keys)
            values[x] = y
            assert rec(x, p, graphs, j) == rec(y, p, graphs, q)
            count += 1
        for x, y in values.items():
            for i, b in enumerate(x):
                if not b:
                    higher = values[x[:i]+(1,)+x[i+1:]]
                    assert all(a <= b for a, b in zip(y, higher))
    print('All binary labels on the nine ranks, all four-bit inputs, all cube edges:', count, 'inputs')


def samples():
    rng = Random(7833)
    count = 0
    for p, q in [(3, 2), (5, 3), (5, 4)]:
        graphs = graph_masks(p, 2)
        for j in range(q+1):
            m, colors = size(p, j), 1 << (q-j)
            layout = restriction(p, q, j)
            for mode in range(3):
                n = colors*m+1
                if mode == 0:
                    keys = [k % colors for k in range(n)]
                elif mode == 1:
                    keys = [min(k//m, colors-1) for k in range(n)]
                else:
                    keys = [rng.randrange(colors) for _ in range(n)]
                x = [0]*m
                order = rng.sample(range(m), m)
                last = None
                for d in range(m+1):
                    y = lift(layout, x, keys)
                    assert rec(x, p, graphs, j) == rec(y, p, graphs, q)
                    if last is not None:
                        assert all(a <= b for a, b in zip(last, y))
                    last = y
                    if d < m:
                        x[order[d]] = 1
                    count += 1
    print('Larger restrictions, all resource splits, sampled chains:', count, 'inputs')


def complements():
    total = 0
    for n in range(1, 11):
        for x in product([0, 1], repeat=n):
            # Monotone use of a one-hot rank label.
            rank = sum(x)
            via_label = [any((rank == d) and sum(x[:i]+x[i+1:]) >= d for d in range(n+1))
                         for i in range(n)]
            # With no label, one NOT per binary digit suffices.
            k = n.bit_length()
            previous = []
            for h in range(k-1, -1, -1):
                # Previous outputs are complements of the high digits of rank.
                bonus = sum((1 << l)*b for l, b in previous)
                bound = (1 << k)-(1 << h)
                bit = int(sum(x)+bonus >= bound)
                assert bit == ((rank >> h) & 1)
                previous.append((h, 1-bit))
            complement = sum((1 << h)*b for h, b in previous)
            assert complement == (1 << k)-1-rank
            via_not = [sum(x[:i]+x[i+1:])+complement >= (1 << k)-1 for i in range(n)]
            assert via_not == via_label == [not v for v in x]
            total += 1
    print('Exact rank and binary NOT reconstruction, all masks up to length ten:', total)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    exhaustive()
    samples()
    complements()


if __name__ == '__main__':
    main()
    print('PASS')
