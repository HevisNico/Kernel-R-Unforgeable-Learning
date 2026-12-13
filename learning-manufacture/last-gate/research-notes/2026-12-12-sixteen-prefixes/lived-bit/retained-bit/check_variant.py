"""Initial measurement with three-of-four subsets. Distinct from the proof family."""
from itertools import combinations
import shortage as s
from banks import compile_three
from check_physical import build, published, confirm


def subset_test():
    f = [(-2, 1)]
    for x, start, n in [(-1, 3, 6), (2, 9, 8)]:
        names = tuple(range(start, start+n))
        f.extend((x, i, j) for i, j in combinations(names, 2))
        for i in range(0, n, 2):
            a, b, c, d = (names[(i+j) % n] for j in range(4))
            f.append((-a, -b, c, d))
    n, gates = 16, []
    for _ in range(3):
        left = tuple(range(n+1, n+5))
        right = tuple(range(n+5, n+9))
        n += 8
        for group in (left, right):
            f.extend((-i, -j) for i, j in combinations(group, 2))
        for size in (3, 4):
            for subset in combinations(range(4), size):
                n += 1
                gates.append(n)
                f.extend((-n, left[i], right[i]) for i in subset)
    total, clauses, recipe = compile_three(f + [(2, *gates)])
    lessons, orders = build(total, clauses)
    public = lessons, 'D', orders[0][:2]
    base, new, proof = s.Work(), s.Work(), []
    assert published.read(*public, base) == 1
    assert s.read(*public, new, proof, relations=True) == 1
    assert new.stop == 'forced' and not new.visits
    word = [0] + [1]*16 + [0]*(n-16)
    for row in recipe:
        word.append(int(not any(word[abs(x)] == (x > 0) for x in row)))
    confirm(lessons, orders, clauses, word, 1)
    print('Three-of-four variant, three groups, old conflicts/decisions',
          (base.learned, base.visits), 'checked exclusions', len(proof),
          'new decisions', new.visits, 'replayed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    subset_test()
