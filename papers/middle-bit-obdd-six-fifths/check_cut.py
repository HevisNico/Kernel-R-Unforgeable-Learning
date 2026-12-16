"""Exact verification of the finite cut lemma. Python 3.10+, standard library."""
from itertools import combinations
from pathlib import Path
import json


class Form(dict):
    """Integer linear form in named real variables."""

    def __add__(self, other):
        out = Form(self)
        for key, value in other.items():
            out[key] = out.get(key, 0) + value
            if not out[key]:
                del out[key]
        return out

    def __rmul__(self, n):
        return Form({key: n * v for key, v in self.items() if n * v})

    def __sub__(self, other):
        return self + (-1) * other


def var(name):
    return Form({name: 1})


def ge(expr):
    return expr, False


def gt(expr):
    return expr, True


def eq(expr):
    return [ge(expr), ge((-1) * expr)]


# P, U and T use H at p, the minimum unread index, and p/2.
# X uses L at the gap endpoint. E uses the extended high test.
TESTS = {"R--": "PU", "Rx-": "UTE", "R-y": "UE", "Rxy": "PXE",
         "C--": "PU", "Cx-": "P", "C-y": "PE", "Cxy": "P"}


def system(case, endpoint=False):
    """Rows hold jointly. Each clause is a list of alternative row lists."""
    cap = case[0] == "C"
    ix, iy = case[1] == "x", case[2] == "y"
    tests = "" if endpoint else TESTS[case]
    G, a, b, u, w, p = map(var, "G a b u w p".split())
    zero, n = Form(), 5 * G
    q, d, end = 4 * G - a - b, (2 * G if cap else w), n - w
    R = n - d
    rows = [gt(G), ge(a), ge(b), ge(q), ge(u), ge(w), ge(end - u),
            ge(p - G), ge(4 * G - p), ge(d - q), ge(u - q),
            ge(w - 2 * G if cap else 2 * G - w)]
    clauses = []
    limit = 2 * G if cap else 4 * G
    rows.append(ge(limit - p))
    if endpoint:
        rows.extend(eq(p - limit))
    else:
        clauses.append([[ge(p - a), ge(p - b)],
                        [ge(2 * p - (4 if cap else 5) * G)]])

    # Cumulative counts at finitely many knots, extended constantly.
    knots = {"U": [], "V": []}

    def value(factor, point):
        entries = knots[factor]
        for x, y in entries:
            if x == point:
                return y
        y = var(factor + str(len(entries)))
        total = a if factor == "U" else b
        rows.extend([ge(y), ge(total - y)])
        entries.append((point, y))
        return y

    def U(t):
        return value("U", t)

    def V(t):
        return value("V", t)

    for F, total in [(U, a), (V, b)]:
        rows.extend(eq(F(zero)))
        rows.extend(eq(F(n) - total))
    rows.extend(eq(U(u)))
    rows.extend(eq(V(end) - b))
    rows.extend(eq(U(R) - a + d - q))
    f = u - V(u)
    rows.extend([ge(f - q), ge(2 * G - V(2 * G) - q)])

    i = j = si = hj = zero
    if ix:
        r, v = var("r"), var("v")
        z = v - p
        i = z - r
        si = i - U(z) + U(r)
        rows.extend([ge(r), gt(i), ge(end - v), gt(si)])
        rows.extend(eq(V(v) - V(r)))
    if iy:
        l, t = var("l"), var("t")
        m = l + p
        j = t - m
        hj = j - V(t) + V(m)
        rows.extend([ge(l - u), gt(j), ge(n - t), gt(hj)])
        rows.extend(eq(U(t) - U(l)))
    s = si + R - end - U(R) + U(end)
    h = hj + f
    rows.extend([gt(h + 2 * s - p), gt(h + i + w - d - p), gt(s + u + j - p)])

    # Each knot requested so far lies in [0,n]. Include the p, n-p
    # and (when needed) half-precision knots in this first batch.
    for F in (U, V):
        if "P" in tests or "E" in tests:
            F(p)
            F(n - p)
        if "T" in tests:
            F(var("half"))
            F(n - var("half"))
    for factor, total in (("U", a), ("V", b)):
        for x, y in knots[factor]:
            rows.extend([ge(x - y), ge(n - x - total + y)])
    rows.extend([ge(s), ge(h), ge(i - si), ge(j - hj), ge(end - b - f),
                 ge(4 * G - d - b), ge(b + G - u), ge(2 * G - q)])
    if ix:
        rows.extend([ge(end - b - p - i), ge(end - v - b + V(v))])
    if iy:
        rows.extend([ge(n - u - a - p - j), ge(n - a - p - V(u) - h)])

    for rev in (False, True):
        if not rev:
            X, Y, ax, by, u0, w0, miss = U, V, a, b, u, w, q
            L = v if ix else None
        else:
            def X(x):
                return b - V(n - x)

            def Y(x):
                return a - U(n - x)

            ax, by, u0, w0, miss = b, a, w, u, f
            L = n - l if iy else None
        if "P" in tests:
            rows.append(gt(p - ax + X(p) - Y(2 * p) + Y(p)))
        if "T" in tests:
            half = var("half")
            rows.extend(eq(2 * half - p))
            rows.append(gt(p - ax + X(half)))
        if "U" in tests:
            # X(u0) = 0. Branch at p/2 and p.
            base = p - ax - Y(u0 + p)
            clauses.append([[gt(p - 2 * u0)],
                            [ge(p - u0), gt(base + Y(2 * p - u0))],
                            [ge(u0 - p), gt(base + Y(u0))]])
        if L is None:
            continue
        if "X" in tests:
            A, B = X(L), by - Y(L)
            clauses.append([[gt(2 * p - L - B)], [gt(1000 * (p - A - B) + G)],
                            [gt(2 * p - A - 2 * B - u0)]])
        if "E" in tests:
            A, B = ax - X(p), by - Y(L)
            S = A + B
            clauses.append([[gt(p - S)], [gt(1000 * (n - S - L - miss) + G)],
                            [gt(p - A - miss), gt(n - w0 - S - miss - p)]])

    for entries in knots.values():
        for (x, y), (xx, yy) in combinations(entries, 2):
            dx, dy = xx - x, yy - y
            clauses.append([[ge(dy), ge(dx - dy)], [ge(y - yy), ge(dy - dx)]])
    return rows, clauses


def problems():
    for case in TESTS:
        yield case, system(case)
        yield case + "-end", system(case, True)


def verify(rows, clauses, node):
    """Internal node [clause, children]. Leaf is a flat list of index, weight pairs."""
    if type(node) is not list or len(node) < 2:
        raise ValueError("invalid proof node")
    if type(node[1]) is list:
        i, children = node
        if type(i) is not int or not 0 <= i < len(clauses):
            raise ValueError("invalid clause")
        if len(children) != len(clauses[i]):
            raise ValueError("uncovered alternatives")
        return sum(verify(rows + option, clauses, child)
                   for option, child in zip(clauses[i], children))
    if len(node) % 2:
        raise ValueError("incomplete leaf")
    total, strict = Form(), False
    for i, weight in zip(node[::2], node[1::2]):
        if type(i) is not int or not 0 <= i < len(rows):
            raise ValueError("invalid row")
        if type(weight) is not int or weight <= 0:
            raise ValueError("invalid multiplier")
        expression, positive = rows[i]
        total = total + weight * expression
        strict |= positive
    if total or not strict:
        raise ValueError("leaf does not prove a strict contradiction")
    return 1


if __name__ == "__main__":
    proof = json.loads(Path(__file__).with_name("cut.json").read_text(encoding="utf-8"))
    count = 0
    for name, (rows, clauses) in problems():
        size = verify(rows, clauses, proof[name])
        print(name, size)
        count += size
    print("All cases verified.", count, "integer contradictions.")

