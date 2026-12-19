"""Exhaust shared test tables and pairs of hosts on the binary K4 example."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import log2


def check_tables(entropy, divergence):
    edges = list(combinations(range(4), 2))
    words = list(product(range(2), repeat=4))
    columns = [tuple(x[i] ^ x[j] for x in words) for i, j in edges]

    def evaluations(host):
        return list(zip(*(columns[i] for i in host)))

    # The predicate is exact membership in the first image. Ask which
    # other hosts it is sound for with distance threshold two.
    answer = set(evaluations(range(6)))
    classes = defaultdict(list)
    for host in permutations(range(6)):
        image = evaluations(host)
        if all(any(sum(x != y for x, y in zip(a, b)) < 2 for b in image) for a in answer):
            tests = tuple(i for i, value in enumerate(image) if value in answer)
            assert tests
            classes[tests].append(host)

    trials = 0
    for tests, hosts in classes.items():
        # A fixed reference from the class accepts these same tests.
        reference = hosts[0]
        deficit = 4 - log2(len(tests))

        @lru_cache(maxsize=None)
        def local(a, b, center):
            # Each position has two draws. With two-element supports the
            # second row is fresh if and only if the supports differ.
            kept = [a] if a == b else [a, b]
            ids = sorted(set().union(*(edges[i] for i in kept)))
            data = [tuple(words[t][j] for j in ids) for t in tests]
            cost = len(ids) - entropy(data)
            errors = [sum(columns[i][t] != columns[center][t] for t in tests) / len(tests)
                      for i in kept]
            assert sum(divergence(d, 0.5) for d in errors) <= 1 + cost + 1e-10
            return cost

        for first, second in product(hosts, repeat=2):
            total = sum(local(a, b, c) for a, b, c in zip(first, second, reference))
            # Every hidden index has degree three in each draw.
            assert total <= 6 * deficit + 1e-10
            trials += 1
    assert (len(classes), sum(map(len, classes.values())), trials) == (11, 360, 13248)
    print(f"K4: 720 hosts, 360 sound, {len(classes)} shared tables, {trials} ordered pairs")
