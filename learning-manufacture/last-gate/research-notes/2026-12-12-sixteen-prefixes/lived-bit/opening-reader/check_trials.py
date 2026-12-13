"""Crossed choices, with and without intermediate names."""
from itertools import combinations, product
from affine import guards
from reader import (choose, lift, prefer, probe, pure_bits, shared_contexts,
                    small_steps, Work)
from signals import detect
from affine import compress_parallel


def crossed(k, split):
    """Each z is impossible. A common escape forces the marked variable."""
    if k < 3:
        raise ValueError('Need at least three groups.')
    clauses, zs = [], []
    def pad(x, start, size):
        private = tuple(range(start, start+size))
        clauses.extend((x, i, j) for i, j in combinations(private, 2))
        for i in range(0, size, 2):
            a, b, c, d = (private[(i+j) % size] for j in range(4))
            clauses.append((-a, -b, c, d))

    # Mark m=1, escape s=2. The clauses force s -> m.
    clauses.append((-2, 1))
    pad(-1, 3, 8)
    pad(2, 11, 8)
    pad(2, 19, 8)
    n = 26
    for _ in range(k):
        left = (n+1, n+2, n+3)
        right = (n+4, n+5, n+6)
        z = n+7
        zs.append(z)
        n += 7
        for group in (left, right):
            clauses.append(tuple(-v for v in group))
            for x in group:
                pad(x, n+1, 8)
                n += 8
        for a, b in product(left, right):
            if split:
                d = n+1
                clauses.extend(((-z, a, d), (-d, a, b)))
                pad(d, d+1, 6)
                n += 7
            else:
                clauses.append((-z, a, b))
    return clauses + [(2, *zs)]


def main():
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for split, sizes in [(False, (3, 4, 12, 32)), (True, (3, 4, 12, 32))]:
        for k in sizes:
            f = crossed(k, split)
            g = guards(f)
            # Directly exhibit a model, independently of the bit reader.
            # Set every padding variable true, both m and s true, all other
            # original variables false. d can be false in every split pair.
            stride = 118 if split else 55
            zeros = set()
            for group in range(k):
                base = 27 + stride*group
                zeros.update(range(base, base+7))
                if split:
                    zeros.update(range(base+55, base+118, 7))
            assert all(any((abs(x) not in zeros) == (x > 0) for x in c) for c in f)
            if split and k == 3:
                # The smaller example also runs the exact search without the join.
                old = Work()
                assert not pure_bits(g) and not detect(g)
                assert not prefer(g, 0) and not prefer(g, 1)
                assert compress_parallel(g) == g and not shared_contexts(g)[1]
                small_steps(g.copy(), old)
                assert not old.projected and not probe(g, old)
                assert lift(g, old) == 1 and old.learned >= 9**(k-1)
                print('Before joining, split k=3, learned', old.learned,
                      'decisions', old.visits)
            w = Work()
            assert choose(g, w) == 1
            assert not w.visits and not w.learned and (not split or w.joins)
            print('Split' if split else 'Direct', 'groups', k, 'clauses', len(f),
                  'joins', w.joins, 'shared', w.shared, 'decisions', w.visits)


if __name__ == '__main__':
    main()
