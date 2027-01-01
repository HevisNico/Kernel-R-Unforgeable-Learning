"""Exact two-epoch SGD checks. Run python3 twopass.py with assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

N = 6
GAMMA = Q(19, 9)
RATES = (Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
# Edges index public predictors. A is the unsigned edge-by-vertex incidence matrix.
PATH = tuple((i, i + 1) for i in range(N - 1))
PAIRS = PATH[::2]
# Sites are 0 to N-1. Anchors are twelve distinct training IDs with feature e_0.
ANCHORS = tuple(range(12))
DELETE = 0


def dot(x, w):
    return sum(value * w[j] for j, value in x.items())


def catalogue(edges):
    """Sparse features with anchor coordinate 0, private 1..N, then public."""
    b = max(sum(i in edge for edge in edges) for i in range(N))
    data = {key: {0: Q(1)} for key in ANCHORS}
    probes = []
    for i in range(N):
        a = {j: Q(1, 3*b) for j, e in enumerate(edges, N+1) if i in e}
        for s in (-1, 1):
            data[i, s, 0] = {i+1: Q(s)}
            data[i, s, 1] = {i+1: Q(-s, 3)} | {j: 2*s*v for j, v in a.items()}
            data[i, s, 2] = {i+1: Q(-2*s, 3)} | {j: -s*v for j, v in a.items()}
        probe = {i+1: Q(1), 0: 4*GAMMA/5} | a
        probes.append({j: v/2 for j, v in probe.items()})
    assert all(dot(x, x) <= 1 for x in (*data.values(), *probes))
    return data, probes, b


def streams(word):
    columns = [(i, u*s, j) for u in (1, -1) for i, s in enumerate(word) for j in range(3)]
    rows = [(i, u*s, j) for i, s in enumerate(word) for u in (1, -1) for j in range(3)]
    yield 3*N, columns + list(reversed(ANCHORS))
    yield 6, list(ANCHORS[:6]) + rows + list(ANCHORS[6:])


def train(data, dim, word, eta, remove=False):
    """Target one for every row. Each step uses the actual mean half squared loss."""
    w = (Q(0),) * dim
    trace = []
    for width, ids in streams(word):
        assert len(ids) == len(data) and set(ids) == set(data)
        if remove:
            ids.remove(DELETE)
        for start in range(0, len(ids), width):
            batch = ids[start:start+width]
            loss, g = Q(0), [Q(0)] * dim
            for key in batch:
                x = data[key]
                error = dot(x, w) - 1
                loss += error**2 / 2
                for j, value in x.items():
                    g[j] += error * value
            grad = tuple(v/len(batch) for v in g)
            w = tuple(v - eta*d for v, d in zip(w, grad))
            trace.append((loss/len(batch), grad, w))
    return tuple(trace)


def check(name, edges, eta):
    data, probes, b = catalogue(edges)
    dim, h = 1 + N + len(edges), eta/6
    logs, sums, answers, fitted = {}, {}, {}, {}
    margin = None
    for word in product((-1, 1), repeat=N):
        ax = tuple(word[i] + word[j] for i, j in edges)
        original = train(data, dim, word, eta)
        replay = train(data, dim, word, eta, remove=True)
        assert len(original) == len(replay) == 11
        # Compare the entire factual trace in both directions, including every loss.
        assert logs.setdefault(ax, original) == original
        assert sums.setdefault(original, ax) == ax
        assert original[0][1][N+1:] == tuple(Q(-v, 9*b*N) for v in ax)
        for (_, _, a), (_, _, c) in zip(original, replay):
            assert a[N+1:] == c[N+1:]
            assert not any(a[1:N+1])
        a, c = original[-1][-1], replay[-1][-1]
        assert fitted.setdefault(a, ax) == ax
        assert a[0] == 1 - (1-eta)**3
        assert c[0] - a[0] == -5*h*h*(1-eta)**2
        assert c[1:N+1] == tuple(-GAMMA*h*h*s for s in word)
        delta = [dot(q, c) - dot(q, a) for q in probes]
        assert delta == [-GAMMA*h*h*(s + 4*(1-eta)**2)/2 for s in word]
        signs = tuple((d > 0) - (d < 0) for d in delta)
        if eta < Q(1, 2):
            assert signs == (-1,) * N
        elif eta == Q(1, 2):
            assert signs == tuple(-1 if s == 1 else 0 for s in word)
        else:
            assert signs == tuple(-s for s in word)
        answers.setdefault(ax, set()).add(signs)
        worst = min(map(abs, delta))
        margin = worst if margin is None else min(margin, worst)

    assert margin == GAMMA*h*h*abs(1 - 4*(1-eta)**2)/2
    counts = Counter(map(len, answers.values()))
    expected = {1: 8, 2: 12, 4: 6, 8: 1} if edges == PAIRS else {1: 62, 2: 1}
    assert counts == (expected if eta >= Q(1, 2) else {1: sum(expected.values())})
    bits = Q(sum(k * (k.bit_length()-1) * num for k, num in counts.items()), 2**N)
    print(name, eta, len(logs), max(counts), bits, margin)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    print("graph rate records max_answers conditional_bits min_abs_change")
    for graph, edges in (("pairs", PAIRS), ("path", PATH)):
        for rate in RATES:
            check(graph, edges, rate)
