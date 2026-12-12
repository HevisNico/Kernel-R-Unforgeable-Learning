"""A controlled nine-letter A5 experiment. All 60 labels occur once.

The decoder is given public row products alone. It uses no hidden anchor.
This finite designed host is not an independent random host.
"""
from functools import reduce
from itertools import permutations

from replay import compile_replay, from_cnf, run
from check import verify


def even(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0


E = tuple(range(5))
G = tuple(p for p in permutations(E) if even(p))
assert len(G) == 60 and G[0] == E


def mul(a, b):
    return tuple(a[i] for i in b)  # a after b


def inv(a):
    return tuple(a.index(i) for i in range(5))


def product(row, word):
    return reduce(mul, (word[i] for i in row), E)


def context_rows():
    rows = []
    for k in range(3, 60):
        s = tuple(i for i in range(3, 60) if i != k)[:8]
        rows.extend([s+(2,), s+(k,), (2,)+s, (k,)+s])
    assert len(rows) == 228
    assert all(len(set(r)) == len(r) == 9 for r in rows)
    return rows


def recover(rows, y):
    """Enumerate all balanced completions by trying each possible anchor z[2]."""
    assert len(rows) == len(y) == 228
    candidates = []
    for anchor in G:
        tail = [anchor]
        for j in range(0, 228, 4):
            p, q, r, s = y[j:j+4]
            letter = mul(anchor, mul(inv(p), q))
            if mul(letter, inv(anchor)) != mul(s, inv(r)):
                break
            tail.append(letter)
        if len(set(tail)) != 58:
            continue
        for first in permutations(sorted(set(G)-set(tail))):
            z = first + tuple(tail)
            if all(product(r, z) == value for r, value in zip(rows, y)):
                candidates.append(z)
    return candidates


def residual_plan(candidates, last):
    """Input 0 is the hidden pair. Inputs 1..59 are disclosed indicator pairs.

    The only private choice left by the context rows is which of the two
    candidate orders is actual. The public final row determines the test.
    """
    assert sorted(int(z[0] == E) for z in candidates) == [0, 1]
    clauses = []
    for z in candidates:
        product_z = product(last, z)
        disable = -1 if z[0] == E else 1
        for j, g in enumerate(G[1:], 2):
            clauses.append((disable, j if g == product_z else -j))
    return compile_replay(from_cnf(60, clauses))


def check():
    # Uniform over possible distinct letters in positions 1 and 2, with z[0]=e.
    # Cancellation of the six common factors makes this independent of the tail.
    central = {a: {b for b in G if mul(a,b) == mul(b,a)} for a in G[1:]}
    largest = max(map(len, central.values()))
    assert largest == 5
    counts = [0, 0]
    for a, b in permutations(G[1:], 2):
        assert mul(E, a) == mul(a, E)
        detected = mul(mul(E, b), a) != mul(mul(a, b), E)
        assert detected == (b not in central[a])
        counts[int(detected)] += 1
    assert counts == [122, 3300]
    assert all(len(central[a] - {E, a}) <= 3 for a in G[1:])
    print(f"Largest nonidentity centralizer: {largest}. All 3422 ordered pairs tested.")
    print(f"One interposed letter distinguishes {counts[1]} and misses {counts[0]}.")
    g, h = (1, 2, 0, 3, 4), (0, 2, 3, 1, 4)
    assert g in G and h in G and mul(g, h) != mul(h, g)
    z = (E, g, h) + tuple(p for p in G if p not in (E, g, h))
    rows = context_rows()
    y = [product(r, z) for r in rows]
    candidates = recover(rows, y)
    assert set(candidates) == {z, (g,E)+z[2:]}
    print("A5. 60 balanced letters. 228 public context rows. Two completions.")
    blind = tuple(range(9))
    reveal = (0, 2, 1, 3, 4, 5, 6, 7, 8)
    assert set(blind) == set(reveal)
    for name, last in (("adjacent", blind), ("interposed", reveal)):
        plan = residual_plan(candidates, last)
        plan.check_shape()
        cases = []
        print(f"Final row {last}. {len(plan.triples)} lessons. {plan.ports} ports.")
        for value in G:
            bits = tuple(int(value == g) for g in G[1:])
            possible = sorted(int(w[0] == E) for w in candidates if product(last, w) == value)
            if possible:
                print(f"{name}, product {value}, compatible pivot bits {possible}")
            for x in (0,1):
                cases.append(((x,)+bits, int(x in possible)))
        assert verify(plan, cases) == 2
        values = {product(last, w) for w in candidates}
        assert len(values) == (1 if name == 'adjacent' else 2)
        # Negative control. A malformed public indicator vector has no completion.
        assert all(len(run(plan.ordered((x,)+(1,)*59, True))[0]) == plan.ports-3
                   for x in (0,1))
    print("240 valid codeword/pivot tests and four malformed inputs passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check()
