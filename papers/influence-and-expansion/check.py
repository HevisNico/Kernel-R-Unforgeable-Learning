"""Two gradient steps, evaluated from the actual rows with rational arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import log2

N = 4
B = 2*N + 2
b = Q(1, 2)
rates = (Q(1, 20), Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4))


def dot(x, y):
    return sum(a*c for a, c in zip(x, y, strict=True))


def mv(A, x):
    return tuple(dot(row, x) for row in A)


def gram(sets):
    rows = [tuple(int(i in e) for i in range(N)) for e in sets]
    gram = [[sum(a[i]*a[j] for a in rows) for j in range(N)] for i in range(N)]
    c = max(1, max(map(sum, gram)))
    return tuple(tuple(Q(x, c) for x in row) for row in gram)


def catalogue(A):
    rows = {}
    for i, s, t in product(range(N), (-1, 1), (-1, 1)):
        z = tuple(A[j][i] + t*(i == j) for j in range(N)) + (b*t*s,)
        rows[i, s, t] = (z, s)
    for batch, sign in product(range(2), (-1, 1)):
        rows[batch, sign] = ((0,)*N + (sign,), 1)
    return rows


def stream(f):
    plan = []
    for batch in range(2):
        plan.extend([(batch, -1), (batch, 1)])
        for i, t in product(range(N), (-1, 1)):
            plan.append((i, (-1)**batch*f[i], t))
    assert len(set(plan)) == len(plan) == 2*B and plan[B] == (1, -1)
    return plan


def train(rows, order, h, mean=False):
    w = (Q(0),)*(N+1)
    trace = []
    for lo in range(0, len(order), B):
        group = [rows[k] for k in order[lo:lo+B]]
        d = len(group) if mean else B
        res = [dot(x, w)-y for x, y in group]
        loss = dot(res, res)/(2*d)
        grad = tuple(sum(r*x[j] for r, (x, _) in zip(res, group))/d for j in range(N+1))
        w = tuple(z-B*h*g for z, g in zip(w, grad))
        trace.append((loss, grad, w))
    return w, tuple(trace)


def sign(x):
    return (x > 0) - (x < 0)


def test(A, h):
    rows = catalogue(A)
    fibers, endpoints = {}, {}
    observations = defaultdict(dict)
    for f in product((-1, 1), repeat=N):
        y = mv(A, f)
        py = tuple(2*(yi + a2) for yi, a2 in zip(y, mv(A, mv(A, y))))
        T = dot(f, y)
        plan = stream(f)
        w, trace = train(rows, plan, h)
        assert trace[0][2] == tuple(2*h*z for z in y)+(0,)
        assert w == tuple(-2*h*h*z for z in py)+(4*b*h*h*T,)
        assert fibers.setdefault(y, trace) == trace
        assert endpoints.setdefault(w, y) == y
        assert T >= 0
        kept = [k for k in plan if k != (0, 1)]
        assert kept[B-1] == (1, -1)
        for mean in (False, True):
            c, _ = train(rows, kept, h, mean)
            t = Q(B, B-1) if mean else Q(1)
            got = tuple(((c[i]-w[i])+b*(c[-1]-w[-1]))/(t*b*h) for i in range(N))
            want = tuple(-1+(6-4*f[i])*h + (Q(2, B)*(
                1-(y[i]+h*py[i])/b+2*h*b*T) if mean else 0) for i in range(N))
            assert got == want
            signs = tuple(map(sign, got))
            observations[mean, y][f] = signs
            if not mean:
                if Q(1, 10) <= h <= Q(1, 2):
                    assert all((s < 0 or (s == 0 and h == Q(1, 2))) == (a == 1)
                               for s, a in zip(signs, f))
                else:
                    assert signs == ((-1 if h < Q(1, 10) else 1),)*N
            if mean and h == Q(1, 2):
                opposite = tuple(2*z+a for z, a in zip(y, mv(A, mv(A, y))))
                active = [z/b >= 1+b*T for z in opposite]
                assert all(not a or -z/b < 1+b*T for a, z in zip(active, opposite))
                assert all((s <= 0) == (a and r == 1)
                           for s, a, r in zip(signs, active, f))
    assert len(fibers) == len(endpoints)
    return observations


def components(fiber, k):
    graph = {s: {s} for s in fiber.values()}
    for f, u in fiber.items():
        for g, v in fiber.items():
            if sum(x != y for x, y in zip(f, g)) <= k:
                graph[u].add(v)
    label = {}
    for s in graph:
        todo = [s]
        while todo:
            v = todo.pop()
            if v not in label:
                label[v] = s
                todo.extend(graph[v])
    return Counter(label[s] for s in fiber.values())


def entropy(obs, mean, k):
    total = 0.
    for (flag, _), fiber in obs.items():
        if flag == mean:
            total += sum(c*log2(len(fiber)/c) for c in components(fiber, k).values())
    return total/2**N


def main():
    designs = {
        "zero": [], "identity": [[i] for i in range(N)], "one mean": [range(N)],
        "pairs": [(0, 1), (2, 3)], "path": [(0, 1), (1, 2), (2, 3)],
        "overlap": [(0, 1, 2), (1, 2, 3)],
    }
    print("Fixed divisor, h = 1/4. Entropies in bits for four sites.")
    print("design       records    raw      K=1      K=2      K=3      K=4")
    for name, sets in designs.items():
        A = gram(sets)
        for h in rates:
            obs = test(A, h)
            for mode in (False, True):
                curve = [entropy(obs, mode, k) for k in range(N+1)]
                assert all(x+1e-12 >= y for x, y in zip(curve, curve[1:]))
                assert curve[-1] == 0
                if h == Q(1, 2) and mode and name == "one mean":
                    assert curve[0] == curve[1] == .5
                if h == Q(1, 4) and not mode:
                    print(f"{name:10s} {len(obs)//2:9d}", *(f"{v:8.5f}" for v in curve))
                    if name == "one mean":
                        assert abs(curve[1] - (1+3*log2(6)/8)) < 1e-12
                        assert curve[2] == 0
                    if name == "path":
                        assert curve[:4] == [1/8]*4
    count = len(designs)*len(rates)*2**N
    print(count, "factual fits,", 2*count, "deletion fits.")
    print("Both endpoint formulas and the full transcript checked exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    main()
