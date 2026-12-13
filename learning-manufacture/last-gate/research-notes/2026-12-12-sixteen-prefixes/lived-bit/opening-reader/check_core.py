"""Small independent controls for the affine engine, complete repairs and CNF."""
from collections import Counter
from itertools import combinations, product, permutations
from random import Random

from affine import flat, contains, conflict, split, support
from cnf import bit, solve
from reader import Work, read, repair, choose, exact_one, odd_images
from ports import project
from signals import detect, verify


def check_affine(rng):
    tests = pairs = 0
    stops = Counter()
    for _ in range(640):
        n = rng.randint(2, 7)
        space = range(0, 2 << n, 2)
        bad = set()
        for _ in range(rng.randint(1, 21)):
            raws = [rng.randrange(2 << n) for _ in range(rng.randint(2, 5))]
            c = flat(raws)
            for x in space:
                assert (c is not None and contains(c, x)) == all(
                    bin((x | 1) & r).count('1') % 2 == 0 for r in raws)
            if c is not None:
                bad.add(c)
        good = {(x >> 1) & 1 for x in space if not any(contains(c, x) for c in bad)}
        w = Work()
        b = choose(bad, w)
        assert not good or b in good
        stops[w.stop] += 1
        for mask, (v, cert) in detect(bad).items():
            assert verify(bad, mask, v, cert)
            assert not good or good == {v}
        tests += 1
        for i in range(1, n + 1):
            t = 1 << i
            active = sorted(c for c in bad if support(c) & t)
            if len(active) < 2:
                continue
            a, b = rng.sample(active, 2)
            result = conflict(split(a, t), split(b, t))
            for x in space:
                trapped = all(contains(a, y) or contains(b, y) for y in (x, x ^ t))
                assert (result is not None and contains(result, x)) == trapped
            pairs += 1
    print('Affine inputs:', tests, 'exhaustive pair projections:', pairs,
          'learned or lifted:', sum(stops[k] for k in ('learned bit', 'lifted', 'no lift')))


def run(lessons, order):
    state = set()
    for label in order:
        if state.isdisjoint(lessons[label]):
            state.update(lessons[label])
    return state


def check_m2(rng):
    counts = Counter()
    for _ in range(420):
        n = rng.randint(3, 8)
        m = rng.randint(2, 6)
        lessons = {i: set(rng.sample(range(m), rng.randint(1, min(m, 3)))) for i in range(n)}
        lessons[0].add(0)
        lessons[1].add(0)
        target = set().union(*lessons.values())
        live = {b for b in (0, 1) for rest in permutations(range(2, n-1))
                if run(lessons, (b, 1-b) + rest) == target}
        bit = read(lessons, n-1, (0, 1))
        assert not live or bit in live
        seq = repair(lessons, n-1, (0, 1))
        assert (seq is not None) == bool(live)
        if live:
            assert seq[:2] == [bit, 1-bit] and sorted(seq) == list(range(n-1))
            assert run(lessons, seq) == target
        counts[len(live)] += 1
    print('M2, all suffix permutations. No, one, both openings:', [counts[i] for i in range(3)])


def check_cnf(rng):
    assert solve([], 0) == () and solve([()], 0) is None
    tests = forced = sat = 0
    for _ in range(480):
        n = rng.randint(1, 8)
        f = [tuple(rng.choice((-1, 1)) * rng.randint(1, n)
                   for _ in range(rng.randint(1, 5))) for _ in range(rng.randint(0, 24))]
        if tests % 19 == 0:
            f.append(())
        words = {v for v in product((0, 1), repeat=n)
                 if all(any(v[abs(x)-1] == (x > 0) for x in c) for c in f)}
        for j in range(1, n + 1):
            predicted = bit(f, j)
            possible = {v[j-1] for v in words}
            assert not possible or predicted in possible
            forced += len(possible) == 1
        actual = solve(f, n)
        assert actual in words if words else actual is None
        sat += bool(words)
        tests += 1
    print('CNF truth tables:', tests, 'satisfiable:', sat, 'forced variables:', forced)


def check_rows():
    # Project arbitrary, overlapping positive rows. Compare the entire set of
    # marked values with direct enumeration, including inconsistent systems.
    rng = Random(68)
    checks = extracted = 0
    for n in range(3, 9):
        pool = [c for size in (1, 2, 3) for c in combinations(range(1, n+1), size)]
        for _ in range(320):
            rows = rng.sample(pool, rng.randint(1, min(10, len(pool))))
            parity, live = set(), set()
            for word in product((0, 1), repeat=n):
                totals = [sum(word[x-1] for x in c) for c in rows]
                if all(t & 1 for t in totals):
                    parity.add(word)
                if all(t == 1 for t in totals):
                    live.add(word[0])
            images = odd_images(n, rows)
            got = set()
            if images is not None:
                dim = max((i for s in images for i in s), default=0)
                for assignment in product((0, 1), repeat=dim):
                    value = (1,) + assignment
                    got.add(tuple(sum(value[i] for i in line) % 2 for line in images[1:]))
            assert got == parity
            answer = exact_one(n, rows)
            assert not live or answer in live
            clauses = project(n, rows)
            if clauses is not None:
                largest = max([1] + [abs(x) for c in clauses for x in c])
                marks = {word[0] for word in product((0, 1), repeat=largest)
                         if all(any(word[abs(x)-1] == (x > 0) for x in c) for c in clauses)}
                assert marks == live
                extracted += 1
            checks += 1
    print('Exact-one tables:', checks, 'full projections compared:', extracted)


def main():
    if not __debug__:
        raise SystemExit('Enable assertions.')
    rng = Random(213)
    check_affine(rng)
    check_m2(rng)
    check_cnf(rng)
    check_rows()


if __name__ == '__main__':
    main()
