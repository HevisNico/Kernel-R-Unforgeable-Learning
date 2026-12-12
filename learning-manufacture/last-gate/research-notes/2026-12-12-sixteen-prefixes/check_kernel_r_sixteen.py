"""Finite checks for Kernel R, 'Sixteen prefixes and one safe deletion'.
Python 3.10+ with the standard library only. No SAT oracle or repository imports.
Truth tables on F_2^4 are integers whose bit j is the value at selector j.
"""
from collections import Counter
from itertools import permutations, product

POINTS = range(16)
ONE = (1 << 16) - 1
X = tuple(sum(1 << j for j in POINTS if (j >> i) & 1) for i in range(4))
RAW = (ONE, *X)


def linear_span(columns):
    span = {0}
    for v in columns:
        span |= {w ^ v for w in span}
    return span


def echelon(columns):
    basis = {}
    for value in columns:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return basis


def in_span(x, basis):
    while x:
        p = x.bit_length() - 1
        if p not in basis:
            return False
        x ^= basis[p]
    return True


def moments(gates):
    wires = RAW + tuple(gates)
    return {f & g for i, f in enumerate(wires) for g in wires[i:]}


def inspect(gates):
    basis = echelon(moments(gates))
    exposed = sum(1 << j for j in POINTS if in_span(1 << j, basis))
    dual = {a for a in AFFINE if all((a & f).bit_count() % 2 == 0
                                     for f in basis.values())}
    assert len(dual) == 1 << (16 - len(basis))
    assert all(a & exposed == 0 for a in dual)
    return len(basis), exposed, dual


AFFINE = linear_span(RAW)


def check_ranks():
    a, b, c, d = X
    g = a & b
    assert inspect(())[0:2] == (11, 0)
    assert inspect((g,))[0:2] == (13, 0)
    assert inspect((g, c & d))[0:2] == (16, ONE)
    assert inspect((g, g & c))[0:2] == (14, g)
    # After an affine coordinate change the first nonlinear product is a*b.
    # Check every ordered pair of forms for the second gate, including reuse.
    forms = linear_span((*RAW, g))
    histogram = Counter()
    for u, v in product(forms, repeat=2):
        rank, exposed, _ = inspect((g, u & v))
        histogram[rank, exposed.bit_count()] += 1
        if rank == 14 and exposed:
            # Polar form of g = x0*x1 has kernel x0=x1=0.
            indices = [i for i in POINTS if exposed >> i & 1]
            assert len({i & 3 for i in indices}) == 1
            for r in moments((g, u & v)):
                parity = r.bit_count() & 1
                vs = sum(((r & x).bit_count() & 1) << j for j, x in enumerate(X))
                assert all(((vs ^ (parity * i)) & 3) == 0 for i in indices)
    assert dict(histogram) == {(13, 0): 544, (14, 0): 864, (14, 4): 1152, (16, 16): 1536}
    print("All 4096 normalized second gates (rank, exposed points):",
          dict(sorted(histogram.items())))
    # Every oriented hyperplane gives the proper rank-15 trace in the note.
    for t in AFFINE - {0, ONE}:
        wires = [ONE, t]
        for x in X:
            if x not in linear_span(wires):
                wires.append(x)
        _, _, y, z, w = wires
        r = (t & y, t & z, t & y & z)
        assert inspect(r[:-1])[1] == 0
        assert inspect(r) == (15, t, {0, ONE ^ t})
    print("All 30 affine half-cubes verified.")


def check_deletion():
    # A finite simulation of the theorem's premise, NOT a method to find
    # a good trace. The simulated chooser is given the true live mask.
    a, b, c, _ = X
    traces = {}
    for choice in range(4):
        t = a if choice & 1 else ONE ^ a
        u = b if choice & 2 else ONE ^ b
        traces[choice] = inspect((t & u, t & u & c))
    for live in range(1 << 16):
        for rank, exposed, dual in traces.values():
            if live.bit_count() == 1 and not (live & exposed):
                continue  # The premise excludes exactly these choices.
            assert rank == 14
            for row in dual - {0}:
                delete = row & -row
                assert not live or live & ~delete
    # A simultaneous deletion can kill two or more live prefixes.
    row = min(traces[0][2] - {0})
    live = row & -row
    rest = row ^ live
    live |= rest & -rest
    assert live.bit_count() == 2 and live & ~row == 0
    print("Single deletion verified on all 65536 live masks.")


def check_degree():
    # For each possible live index i, test that evaluating a polynomial of
    # degree < m at all ones is in the span of evaluations on f(T)=i.
    for m in (1, 2, 3):
        size = 1 << (4*m)
        block = (1 << m) - 1
        monos = [a for a in range(size) if a.bit_count() < m]
        def vec(t):
            return sum(1 << j for j, a in enumerate(monos) if t & a == a)
        slices = [[] for _ in POINTS]
        for t in range(size):
            f = sum(1 << j for j in range(4) if (t >> (j*m)) & block == block)
            slices[f].append(vec(t))
        assert all(in_span(vec(size - 1), echelon(rows)) for rows in slices)
    print("Low-degree evaluation spans verified for m=1,2,3.")


def mul(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    return tuple(p.index(i) for i in range(len(p)))


def check_a5():
    group = [p for p in permutations(range(5)) if
             sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    e = group[0]
    a, c = (0, 1, 3, 4, 2), (1, 2, 0, 3, 4)
    g1, y = (1, 0, 3, 2, 4), (0, 2, 1, 4, 3)
    bits = "010111011111000101100111000010011010010011101011011100001000"
    assert len(group) == len(bits) == 60 and bits.count("1") == 30

    def cl(p):
        return {mul(mul(t, p), inv(t)) for t in group}

    def word(v):
        return mul(mul(mul(mul(v[0], c), v[1]), c), v[2])

    cube = list(product((e, a), repeat=3))
    assert len({word(v) for v in cube}) == 8
    for present, w in enumerate((a, g1)):
        accepted = {mul(x, z) for x in cl(w) for z in cl(a)}
        assert accepted == set(group) - ({e} if present else set())
        for v, target in product(cube, repeat=2):
            prefix = word((v[0], v[1], e))
            delta = mul(mul(inv(prefix), word(target)), inv(v[2]))
            assert (delta in accepted) == (not present or v != target)
    for i, z in enumerate((e, a)):
        root = mul(mul(inv(mul(y, z)), z), y)
        assert int(bits[group.index(root)]) == i
    print("A5: 128 guard decisions and both erased-row bits verified.")


def check_encoded_examples():
    # 16 actual normal-form CNF families. Z is the pinned 4-bit prefix,
    # S the query, E_i is [Z_i=S_i], H0,H1 pairwise ANDs, O is X_1.
    # One additional unused variable gives two witnesses per query.
    # A 3-clause is stored by its variable names and its falsifying triple.
    clauses = []
    def define(x, y, out, op):
        for i, j in product(range(2), repeat=2):
            clauses.append(((x, y, out), (i, j, 1 - int(op(i, j)))))
    for i in range(4):
        define("Z"+str(i), "S"+str(i), "E"+str(i), lambda x,y: x == y)
    for x, y, out in (("E0","E1","H0"), ("E2","E3","H1"), ("H0","H1","O")):
        define(x, y, out, lambda x,y: x & y)
    assert len(clauses) == 28 and all(len(set(ids)) == 3 for ids, _ in clauses)
    names = ("E0","E1","E2","E3","H0","H1","O")
    for p, s in product(POINTS, repeat=2):
        # The eight unit clauses are implemented by substitution.
        fixed = {name+str(i): (num >> i) & 1
                 for name, num in (("Z", p), ("S", s)) for i in range(4)}
        roots = []
        for vals in product(range(2), repeat=7):
            env = {**fixed, **dict(zip(names, vals))}
            if all(tuple(env[v] for v in ids) != bad for ids, bad in clauses):
                roots.extend([env["O"]] * 2)
        assert roots == [int(p == s)] * 2
    print("256 CNF queries verified. Each forces a bit and has two witnesses.")


if __name__ == "__main__":
    check_a5()
    check_encoded_examples()
    check_ranks()
    check_deletion()
    check_degree()
