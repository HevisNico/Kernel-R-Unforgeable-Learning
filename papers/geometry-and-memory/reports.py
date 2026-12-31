"""Report-only test with integer entropy comparisons, including a nonabelian example."""
from collections import Counter, defaultdict
from itertools import product, permutations
from math import prod
from channels import difference_form


def observable(hist, q):
    """The input is just output counts for (12,23,13) and the number of states."""
    size = sum(hist.values())

    def marginal(*coords):
        out = Counter()
        for word, count in hist.items():
            out[tuple(word[i] for i in coords)] += count
        return out

    pairs = [(0, 1), (0, 2), (1, 2)]
    first = [marginal(i) for i in range(3)]
    joint = [marginal(i, j) for i, j in pairs]
    for (i, j), counts in zip(pairs, joint):
        for (x, y), v in counts.items():
            if size*v != first[i][x,]*first[j][y,]:
                return False
    # Independence follows also at missing pairs by summing to one.
    def power(counts):
        return prod(n**n for n in counts.values() if n)
    return size**size * power(hist) == q**size * power(joint[0]) * power(first[2])


def histogram(prior, table):
    """Integer counts. All rows of the table have the same total."""
    hist = Counter()
    q = len(prior)
    assert len(set(map(sum, table))) == 1
    nz = [tuple((i, m) for i, m in enumerate(row) if m) for row in table]
    for x, y, z in product(range(q), repeat=3):
        mass = prior[x]*prior[y]*prior[z]
        for (a, i), (b, j), (c, k) in product(nz[x*q+y], nz[y*q+z], nz[x*q+z]):
            hist[a, b, c] += mass*i*j*k
    return hist


def recover(words):
    """Return a multiplication table using the possible report triples only."""
    full = defaultdict(set)
    for i, j, k in words:
        full[i, j].add(k)
    cells = set(map(frozenset, full.values()))
    by_letter = {i: cell for cell in cells for i in cell}
    assert len(by_letter) == sum(map(len, cells))
    table = {}
    for i, j in product(by_letter, repeat=2):
        output = frozenset(full[i, j])
        assert output in cells
        assert table.setdefault((by_letter[j], by_letter[i]), output) == output
    assert len(table) == len(cells)**2
    return by_letter, table


def exhaustive():
    for prior in [(1, 1), (1, 2), (1, 1, 1), (1, 2, 4)]:
        q = len(prior)
        passed = 0
        for letters in product(range(3), repeat=q*q):
            rows = [tuple(int(i == k) for i in range(3)) for k in letters]
            test = observable(histogram(prior, rows), q)
            assert test == difference_form(rows, prior)
            passed += test
        print(f'Prior {prior}: {passed} of {3**(q*q)} channels passed the entropy test.')


def s3():
    states = list(permutations(range(3)))
    def mul(g, h):
        return tuple(g[h[i]] for i in range(3))
    def inv(g):
        return tuple(g.index(i) for i in range(3))
    # Every increment has two arbitrarily renamed reports with relative weights 1 and 2.
    codes = (8, 1, 5, 6, 9, 0, 4, 2, 11, 3, 10, 7)
    rows = []
    for x, z in product(states, repeat=2):
        k = states.index(mul(z, inv(x)))
        row = [0]*12
        row[codes[2*k]], row[codes[2*k+1]] = 1, 2
        rows.append(row)
    hist = histogram((1,)*6, rows)
    assert observable(hist, 6)
    assert not observable(hist, 12)  # same reports with an extra hidden bit
    letter, table = recover(hist)
    cls = {g: letter[codes[2*i]] for i, g in enumerate(states)}
    assert len(set(cls.values())) == 6
    assert all(table[cls[g], cls[h]] == cls[mul(g, h)] for g, h in product(states, repeat=2))
    assert any(table[x, y] != table[y, x] for x, y in table)
    print(f'S3: {len(hist)} report triples, {len(set(letter.values()))} classes, '
          f'{len(table)} ordered products. All correct.')
    print('Same report law with an extra hidden bit: rejected.')
    # The supports survive this change. The probabilities no longer pass the test.
    rows[0][codes[0]], rows[0][codes[1]] = 2, 1
    biased = histogram((1,)*6, rows)
    assert set(biased) == set(hist) and not observable(biased, 6)
    print('Same support with a state-dependent split: rejected.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    exhaustive()
    s3()
