"""Finite rank certificate for the persistent class count. Exact arithmetic.

The reader sees a scalar path statistic b_j for each requested length j.
It never receives the hidden dimension, a zeroth moment, or a spectral gap.
All examples are checked independently by enumerating transported partitions.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations


def solve(matrix, target):
    """Return None exactly at a singular matrix."""
    rows = [list(row)+[rhs] for row, rhs in zip(matrix, target)]
    for i in range(len(rows)):
        pivot = next((k for k in range(i, len(rows)) if rows[k][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for k in range(len(rows)):
            if k != i:
                rows[k] = [a-rows[k][i]*b for a, b in zip(rows[k], rows[i])]
    return [row[-1] for row in rows]


def identify(query):
    """Use H_d(i,j)=b_{i+j+2} and the first singular H_d."""
    d, seq = 0, []
    while True:
        while len(seq) < 2*d+1:
            seq.append(query(len(seq)+2))
        h = [seq[i:i+d+1] for i in range(d+1)]
        x = solve(h, [F(1)]*(d+1))
        if x is None:
            # H_{d-1} is invertible. Its degree-(d-1) minimizer has the
            # same value as the one for H_d since the last column depends
            # on its predecessors with coefficients summing to one.
            last = solve([row[:-1] for row in h[:-1]], [row[-1] for row in h[:-1]])
            assert sum(last) == 1
            r = 1/sum(previous)
            assert r.denominator == 1 and r >= 1
            return int(r), d, [-v for v in last]+[F(1)]
        previous = x
        d += 1


def partitions(size, word=(0,)):
    if len(word) == size:
        yield word
    else:
        for i in range(max(word)+2):
            yield from partitions(size, word+(i,))


def transported(word, matrix):
    assignments = {(word[i], word[j]) for i, row in enumerate(matrix)
                   for j, p in enumerate(row) if p}
    return len(assignments) == len(set(word)) == len({b for a, b in assignments})


def oracle(pi, letters):
    """Simulate path values from an adjoint-invariant law of transitions."""
    q = len(pi)
    states = range(q)
    law = defaultdict(F)
    for weight, matrix in letters:
        assert weight > 0
        assert all(min(row) >= 0 and sum(row) == 1 for row in matrix)
        law[matrix] += weight
    assert sum(law.values()) == 1
    assert all(sum(w*p[i][j] for p, w in law.items()) == pi[j]
               for i in states for j in states)

    def adjoint(p):
        return tuple(tuple(pi[j]*p[j][i]/pi[i] for j in states) for i in states)

    assert all(law.get(adjoint(p)) == w for p, w in law.items())

    def multiply(p, r):
        return [[sum(p[i][k]*r[k][j] for k in states) for j in states] for i in states]

    state = [[F(int(i == j)) for j in states] for i in states]
    length = 0

    def query(j):
        nonlocal state, length
        assert j >= 2 and length < j
        while length < j:
            terms = [(w, multiply(adjoint(p), multiply(state, p))) for p, w in law.items()]
            state = [[sum(w*t[i][k] for w, t in terms) for k in states] for i in states]
            length += 1
        return sum(state[i][i] for i in states)

    expected = max(len(set(word)) for word in partitions(q)
                   if all(transported(word, p) for p in law))
    return query, expected


def models():
    fair = (F(1, 2),)*2
    for noise in (F(0), F(1, 10**8), F(1)):
        letters = [((1-noise)/2, tuple(tuple(F(j == i ^ k) for j in range(2))
                                       for i in range(2))) for k in range(2)]
        letters.append((noise, (fair, fair)))
        yield f"binary erasure {noise}", fair, [(w, p) for w, p in letters if w]

    skew = (F(1, 2), F(1, 3), F(1, 6))
    split = [(F(1, 2), tuple(tuple(2*skew[j]*(((i == 0) ^ (j == 0)) == k)
                                   for j in range(3)) for i in range(3))) for k in range(2)]
    yield "unequal hidden split", skew, split

    flat = (F(1, 4),)*4
    signs = ((1, 1, -1, -1), (1, -1, 1, -1))
    s, t = signs
    def perturb(f):
        return [(F(1, 4), tuple(tuple((1+k*f(i, j))*F(1, 4) for j in range(4))
                                for i in range(4))) for k in (-1, 1)]
    a = perturb(lambda i, j: s[i]*s[j])
    b = perturb(lambda i, j: F(s[i]*t[j]+t[i]*s[j], 2))
    yield "negative eigenvalue", flat, a+b

    group = tuple(permutations(range(3)))
    letters = []
    for k, g in enumerate(group):
        # Left multiplication on S3, split into k+1 private letter names.
        matrix = tuple(tuple(F(tuple(g[u] for u in x) == z) for z in group) for x in group)
        letters.extend([(F(1, 6*(k+1)), matrix)]*(k+1))
    yield "refined nonabelian action", (F(1, 6),)*6, letters


if __name__ == "__main__":
    print("Model                          rank   last length  classes")
    for name, pi, letters in models():
        query, truth = oracle(pi, letters)
        count, rank, polynomial = identify(query)
        assert count == truth and rank <= 1+(len(pi)-count)*(len(pi)-count+1)//2
        if name == "negative eigenvalue":
            # The other two atoms solve x^2 - x/2 - 1/64 = 0.
            assert polynomial == [F(1, 64), F(31, 64), F(-3, 2), F(1)]
        print(f"{name:<30} {rank:3} {2*rank+2:9} {count:10}")
    print("All adaptive certificates agree with direct partition enumeration.")
