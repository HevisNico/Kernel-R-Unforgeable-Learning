"""Finite checks for the two cumulative coordinates and the deletion counts.

Uses only the Python standard library. All coordinate arithmetic is exact.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def traces(history):
    """Two per-example marginal measures, represented by rational atoms."""
    left, right = Counter(), Counter()
    u = v = F(0)
    # Effective targets after retaining classes 0 and 1.
    targets = (F(1), F(0), F(1, 2))
    for batch, rate in history:
        unit = rate / len(batch)
        for i in batch:
            left[i, u] += unit
            right[i, v] += unit
        inc = unit * sum(targets[i] for i in batch)
        u, v = u + inc, v + rate - inc
    return tuple(sorted(left.items())), tuple(sorted(right.items()))


def check_traces():
    # Normalized batches are distinct. Some have repeated IDs, some overlap.
    alphabet = tuple(product(((0,), (1,), (2,), (0, 1), (0, 0, 2), (0, 1, 2)),
                             (F(1), F(2, 3))))
    seen = set()
    left_only, right_only = set(), set()
    total = 0
    for length in range(5):
        for history in product(alphabet, repeat=length):
            u, v = traces(history)
            left_only.add(u)
            right_only.add(v)
            assert (u, v) not in seen
            seen.add((u, v))
            total += 1
    assert len(left_only) < total and len(right_only) < total
    assert traces([((0, 1), F(1))]) == traces([((1, 0, 0, 1), F(1))])
    print("Schedules / distinct first, second, paired measures:",
          total, len(left_only), len(right_only), len(seen))


def answers(words, width, deleted):
    kept = [v for word in words for v in word if v not in deleted]
    return tuple(tuple(sorted(kept[t:t+width])) for t in range(0, len(kept), width))


def retained(words, width, horizon):
    offset, count, key = 0, 1, []
    for group in words:
        last = 0
        for r in range(1, len(group)):
            x = offset + r
            if x >= width and x % width <= horizon:
                key.append(tuple(sorted(group[:r])))
                count *= comb(len(group)-last, r-last)
                last = r
        offset += len(group)
    return tuple(key), count


def groups(sizes):
    out, start = [], 0
    for n in sizes:
        out.append(tuple(range(start, start+n)))
        start += n
    return out


def check_case(width, sizes, budget):
    batches = groups(sizes)
    ids = tuple(range(sum(sizes)))
    queries = [q for k in range(budget+1) for q in combinations(ids, k)]
    prefix = [ids[:k] for k in range(min(len(ids), width-1, budget)+1)]
    by_key, by_answers, by_prefix, transitions = {}, {}, {}, {}
    histories = 0
    for words in product(*(permutations(b) for b in batches)):
        histories += 1
        key, count = retained(words, width, budget)
        profile = tuple(answers(words, width, q) for q in queries)
        path = tuple(answers(words, width, q) for q in prefix)
        assert by_key.setdefault(key, profile) == profile
        assert by_answers.setdefault(profile, key) == key
        assert by_prefix.setdefault(path, key) == key
        if budget:
            for i in ids:
                after = tuple(tuple(a for a in g if a != i) for g in words)
                nxt = retained(after, width, budget-1)[0]
                assert transitions.setdefault((key, i), nxt) == nxt
    assert count == len(by_answers) == len(by_prefix) == len(by_key)
    return 1, histories, histories*len(queries), histories*len(ids)*int(budget > 0)


def two_epochs():
    # Same requested IDs in two epochs with different first groups.
    orders = (((0, 1, 2), (3, 4, 5)), ((2, 4, 5), (0, 1, 3)))
    ids = range(6)
    for budget in (0, 1, 2):
        queries = [q for k in range(budget+1) for q in combinations(ids, k)]
        profiles = []
        for epoch in orders:
            all_words = product(*(permutations(g) for g in epoch))
            profiles.append({tuple(answers(w, 3, q) for q in queries) for w in all_words})
        combined = {tuple(zip(*pair, strict=True)) for pair in product(*profiles)}
        assert len(combined) == prod(retained(e, 3, budget)[1] for e in orders)
        print("Two epochs, budget, combined profiles:", budget, len(combined))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_traces()
    totals = [0]*4
    for b, m in [(1, 3), (2, 4), (3, 3), (4, 2)]:
        for shape in product(range(b+1), repeat=m):
            for h in range(b+1):
                row = check_case(b, shape, h)
                totals = [x+y for x, y in zip(totals, row, strict=True)]
    print("Shapes with budgets / histories / answers / transitions:", *totals)
    two_epochs()
