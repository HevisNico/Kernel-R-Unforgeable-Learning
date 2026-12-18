"""Exact finite checks for The continuity of lived experience, pp. 2 and 17-18.

No sampling. All probabilities use integer weights or fractions. Only logarithms
and decimals in the report use floating point. Run with assertions enabled.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import log


TRITS = range(3)
STATES = tuple(product(TRITS, repeat=3))
RULES = (0, 1, 2, "reset")
SHIFT = (1, 0, 2)
M = 2998
Z = M + 2
# Five conditional draws and two uniform trits. The second trit is redundant
# for a prescribed shift. This gives every transition the same denominator.
DEN = 9 * Z**5


def syndrome(x):
    return sum(x) % 3


def label(x):
    return (x[1] - x[2]) % 3


def weight(x):
    return M if syndrome(x) == 0 else 1


def write(x, i, v):
    return x[:i] + (v,) + x[i + 1:]


def add(x, y):
    return tuple((u + v) % 3 for u, v in zip(x, y))


def shift(x, step, mask):
    return tuple((v + step * a + mask) % 3 for v, a in zip(x, SHIFT))


def sweep(x):
    row = {x: 1}
    for i in (0, 1, 2, 1, 0):
        out = defaultdict(int)
        for u, w in row.items():
            for value in TRITS:
                y = write(u, i, value)
                out[y] += w * weight(y)
        row = out
    return row


def kernel(step, bath):
    matrix = {}
    choices = TRITS if step == "reset" else (step,) * 3
    for x in STATES:
        row = defaultdict(int)
        for y, w in bath[x].items():
            for delta, mask in product(choices, TRITS):
                row[shift(y, delta, mask)] += w
        assert min(row.values()) > 0 and len(row) == len(STATES)
        assert sum(row.values()) == DEN
        matrix[x] = row
    return matrix


def check_transitions(step, matrix, reverse, p, r):
    for x in STATES:
        assert sum(weight(y) * matrix[y][x] for y in STATES) == weight(x) * DEN
        for i, b in product(TRITS, repeat=2):
            assert sum(matrix[x][y] for y in STATES if y[i] == b) == DEN // 3
        for y in STATES:
            assert weight(x) * matrix[x][y] == weight(y) * reverse[y][x]
            delta = (label(y) - label(x)) % 3
            a = Fraction(1, 3) if step == "reset" else (p if delta == step else r)
            assert Fraction(matrix[x][y], DEN) == a * Fraction(weight(y), 3 * Z)
            for h, b in product(TRITS, repeat=2):
                assert matrix[x][y] == matrix[shift(x, h, b)][shift(y, h, 0)]
                assert matrix[x][y] == matrix[x][shift(y, 0, b)]


def transcript(matrix):
    """The first reading sets the full inspection time. Write after reading."""
    mass = defaultdict(int)

    def visit(t, x, i, opening, record, w):
        v = x[i]
        if t == 0:
            opening = v
        info = (i, v, syndrome(x), x if opening == t else ())
        record = record + (info,)
        if t == 2:
            mass[record] += w
            return
        u = write(x, i, (v + 1 + syndrome(x)) % 3)
        new = (i + 1 + v + syndrome(x) + (x[2] if t == opening else 0)) % 3
        for y in STATES:
            visit(t + 1, y, new, opening, record, w * matrix[u][y])

    for x in STATES:
        visit(0, x, 0, None, (), weight(x))
    assert sum(mass.values()) == 9 * Z * DEN**2
    return dict(mass)


def compare(step, matrix, p, r):
    one = Fraction(sum(
        weight(x) * matrix[x][y] for x, y in product(STATES, repeat=2)
        if label(x) == label(y)
    ), 9 * Z * DEN)
    two = Fraction(sum(
        weight(x) * matrix[x][y] * matrix[y][z]
        for x, y, z in product(STATES, repeat=3) if label(x) != label(z)
    ), 9 * Z * DEN**2)
    if step in (1, 2):
        assert one == r and two == 1 - (2 * p * r + r * r)
    elif step == 0:
        assert one == p and two == 1 - p * p - 2 * r * r
    else:
        assert one == Fraction(1, 3) and two == Fraction(2, 3)
    kl = sum(
        float(Fraction(weight(x) * matrix[x][y], 9 * Z * DEN))
        * log(Fraction(weight(x) * matrix[x][y], weight(y) * matrix[y][x]))
        for x, y in product(STATES, repeat=2)
    )
    target = float(p - r) * log(p / r) if step in (1, 2) else 0.0
    assert abs(kl - target) < 1e-10
    print(f"{str(step):>5}      {float(one):.10f}     {float(two):.10f}  {kl:.10f}")


def training(symbol, deletion):
    w = [0] * 12
    scores, examples = [], []
    for h, i in product(TRITS, repeat=2):
        if deletion and i == 0:
            continue
        j = (i + symbol + h) % 3
        ex = (2 * i, 2 * i + 1, 6 + 2 * j, 7 + 2 * j)
        examples.append(set(ex))
        score = sum(w[u] for u in ex)
        scores.append(score)
        if score < 1:
            for u in ex:
                w[u] += 1
    gram = tuple(len(a & b) for a, b in product(examples, repeat=2))
    return w, scores, gram


def check_training():
    baseline = training(0, False)
    assert baseline[:2] == ([1] * 12, [0] * 3 + [4] * 6)
    for k in TRITS:
        assert training(k, False) == baseline
        w, _, _ = training(k, True)
        assert all(w[6 + 2*i] == w[7 + 2*i] == int(i != k) for i in TRITS)
        assert w[2:4] == [1, 1]  # The connecting examples use these pairs.
    print("Three intact logs agree. One deletion distinguishes all three orders.")


def replay(x, action, s, v):
    # The final syndrome of the sweep is fresh with weights M,1,1.
    representative = (s, 0, 0)
    return add(shift(representative, action * label(x), 0), v)


def check_replay(reset):
    code = [x for x in STATES if syndrome(x) == 0]
    trials = 0
    for x, action in product(STATES, TRITS):
        row = defaultdict(int)
        for s, v in product(TRITS, code):
            y = replay(x, action, s, v)
            row[y] += M if s == 0 else 1
            for c in code:
                other = replay(add(x, c), action, s, v)
                assert syndrome(y) == syndrome(other)
                assert (label(other) - label(y) - action * label(c)) % 3 == 0
                trials += 1
        assert all(row[y] * DEN == 9 * Z * reset[x][y] for y in STATES)
    assert trials == 19683
    print(f"One reset kernel, three linear actions, {trials} paired contrasts.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    check_training()
    bath = {x: sweep(x) for x in STATES}
    matrices = {step: kernel(step, bath) for step in RULES}
    theta = Fraction(M - 1, Z)
    p = (1 + 2 * theta**4) / 3
    r = (1 - p) / 2
    print("p* =", p, " r* =", r)
    print(" rule      Pr(L1=L0)        Pr(L2!=L0)    reversal KL")
    for step, matrix in matrices.items():
        reverse = matrices[step if step == "reset" else (-step) % 3]
        check_transitions(step, matrix, reverse, p, r)
        compare(step, matrix, p, r)
    reference = transcript(matrices[0])
    assert len(reference) == 2187
    assert all(transcript(matrices[j]) == reference for j in (1, 2, "reset"))
    print(f"Identical exact masses for {len(reference)} adaptive transcripts.")
    check_replay(matrices["reset"])


if __name__ == "__main__":
    main()
