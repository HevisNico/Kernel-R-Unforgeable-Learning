#!/usr/bin/env python3
"""Finite checks and direct row access for Local generators for polynomials of growing degree.

Run with Python 3.10 or later. No third-party packages are needed.
With no arguments, run all checks. To compute a single zero-based row,
use "p5 16 42" or "a5 16 42". These examples illustrate the indexing.
The asymptotic claims do not give a security guarantee at the example sizes.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations, product
from random import Random


def sizes(model, s):
    """Return arity, variable degree, matrix group order, n and m."""
    if s < 2:
        raise ValueError("Expected s >= 2.")
    p, delta = {"p5": (5, 10), "a5": (3, 4)}[model]
    order = 1 << (3 * (s - 1))
    return p, delta, order, p * order, delta * order


def matrix(index, s):
    """Index the kernel of reduction modulo two in SL_2(Z/2^s Z)."""
    k = 1 << (s - 1)
    if not 0 <= index < k**3:
        raise ValueError("Matrix index out of range.")
    ab, c = divmod(index, k)
    a, b = divmod(ab, k)
    a, b, c = 2*a + 1, 2*b, 2*c
    d = (1 + b*c) * pow(a, -1, 2*k) % (2*k)
    return a, b, c, d


def encode(mat, s):
    a, b, c, _ = mat
    k = 1 << (s - 1)
    return ((a // 2)*k + b // 2)*k + c // 2


def multiply(x, y, modulus):
    a, b, c, d = x
    e, f, g, h = y
    return tuple(v % modulus for v in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def generator(i):
    """Return the integer entries of U^i V U^(-i)."""
    return 1 + 4*i, -8*i*i, 2, 1 - 4*i


def row(model, s, j):
    """Return the seed indices of row j, rotating A5 slots by row class."""
    p, _, order, _, m = sizes(model, s)
    if not 0 <= j < m:
        raise ValueError(f"Expected 0 <= j < {m}.")
    block, index = divmod(j, order)
    mat = matrix(index, s)
    positions = []
    for a in range(p):
        t = generator(block*p + a + 1)
        z = multiply(mat, t, 1 << s)
        positions.append(a*order + encode(z, s))
    r = block % 3 if model == "a5" else 0
    return tuple(positions[r:] + positions[:r])


def check_boolean():
    """Check every input of the local rules in Section 3."""
    def predicate(a, b, c, u, v):
        return a ^ b ^ c ^ (u & v)
    bits = (0, 1)
    roots = linear = products = 0
    for goal in bits:
        fibre = {(goal ^ b ^ c ^ (u & v), b, c, u, v)
                 for b, c, u, v in product(bits, repeat=4)}
        assert len(fibre) == 16 and all(predicate(*q) == goal for q in fibre)
        roots += len(fibre)
    for u, v, offset in product(bits, repeat=3):
        children = set()
        for r, s, t, w in product(bits, repeat=4):
            q = (t ^ (s & u), w ^ (r & v), u ^ r, v ^ s)
            assert predicate(offset ^ (u & v), *q) == offset ^ t ^ w ^ (r & s)
            children.add(q)
        assert len(children) == 16
        linear += len(children)
    for h, gate, offset, choice in product(bits, bits, bits, range(3)):
        triples = set()
        for a, b, c in product(bits, repeat=3):
            q = [a, b, c]
            q[choice] ^= h & gate
            assert predicate(*q, offset ^ h, gate) == a ^ b ^ c ^ (offset & gate)
            triples.add(tuple(q))
        assert len(triples) == 8
        products += len(triples)
    print(f"P5 masking cases: {roots} root, {linear} linear, {products} product")


def check_routing():
    """Enumerate the two-step example in Section 10, including failed routes."""
    def parity(x):
        return x.bit_count() & 1

    def visible(h, gate, gates, values):
        # The three low bits are the linear children of the top row.
        # Each child uses three more linear bits in its own product row.
        top = (h & gate) ^ parity(values & 7)
        children = tuple(
            ((values >> i) & gates[i]) ^ parity((values >> (3 + 3*i)) & 7)
            for i in range(3)
        )
        return (top,) + children

    failed = reservations = assignments = 0
    for gate, *gates in product((0, 1), repeat=4):
        reservations += 1
        # A child can absorb the request iff its reserved bit is zero.
        # Only the reservations may influence the choice of branch.
        choice = next((i for i in range(3) if gates[i] == 0), None)
        failure = bool(gate and choice is None)
        failed += failure
        seen = [set(), set()]
        for masks in range(1 << 12):
            outputs = []
            for h in (0, 1):
                values = masks
                if gate and not failure:
                    values ^= h << choice
                seen[h].add(values)
                outputs.append(visible(h, gate, gates, values))
                assignments += 1
            assert (outputs[0] != outputs[1]) == failure
        assert all(len(image) == 1 << 12 for image in seen)
    assert (failed, reservations) == (1, 16)
    print(f"Two-step routing: {assignments} assignments, "
          f"{failed}/{reservations} reservations fail")


def compose(x, y):
    return tuple(x[i] for i in y)


def inverse(x):
    return tuple(x.index(i) for i in range(len(x)))


def word(*args):
    z = tuple(range(5))
    for arg in args:
        z = compose(z, arg)
    return z


def check_group():
    """Check the masks, commutator and two-chain identity in Sections 6 and 9."""
    group = [p for p in permutations(range(5))
             if sum(u > v for i, u in enumerate(p) for v in p[i+1:]) % 2 == 0]
    assert len(group) == 60
    u, v = (1, 2, 3, 4, 0), (1, 3, 0, 4, 2)
    assert word(u, v, inverse(u), inverse(v)) == (4, 3, 0, 2, 1)
    a, b = group[8], group[23]
    c = inverse(word(a, b))
    left, right = group[11], group[17]
    ternary = 0
    for pos in range(3):
        outcomes = set()
        for i, j in product(group, repeat=2):
            if pos == 0:
                ls, rs = (left, inverse(right), inverse(i)), (right, i, j)
            elif pos == 1:
                ls, rs = (i, left, inverse(right)), (inverse(left), right, j)
            else:
                ls, rs = (j, i, left), (inverse(i), inverse(left), right)
            z = tuple(word(l, w, r) for l, w, r in zip(ls, (a, b, c), rs))
            assert word(*z) == word(ls[0], rs[2])
            outcomes.add(z)
        assert len(outcomes) == 3600
        ternary += len(outcomes)

    # For each possible side of a binary parent, cancel its inner mask.
    binary = 0
    for pos in range(2):
        outcomes = set()
        for i in group:
            if pos == 0:
                ls, rs = (left, inverse(right)), (right, i)
            else:
                ls, rs = (i, left), (inverse(left), right)
            z = tuple(word(l, w, r) for l, w, r in zip(ls, (a, inverse(a)), rs))
            assert word(*z) == word(ls[0], rs[1])
            outcomes.add(z)
        assert len(outcomes) == len(group)
        binary += len(outcomes)
    print(f"A5 commutator OK. Mask assignments: {ternary} ternary, {binary} binary")

    chains = 0
    rng = Random(20261214)
    for g in group:
        for length in (1, 2, 5, 20):
            x = y = g
            lefts, rights = [], []
            for _ in range(length):
                xx, yy, p, q, s, t = rng.choices(group, k=6)
                lefts.extend((word(x, p, q), inverse(word(xx, p, q))))
                rights.append((inverse(word(s, t, yy)), word(s, t, y)))
                x, y = xx, yy
            rights = [value for pair in reversed(rights) for value in pair]
            assert word(*lefts, word(x, g, y), *rights) == word(g, g, g)
            missing = 12*length + 1
            assert 4*(6*length + 1 + 2*missing) == 3*(4*length + 1 + 3*missing)
            chains += 1
    print(f"Two chains: {chains} sampled identities across all {len(group)} pins")


def check_hosts():
    """Enumerate both covers and compare all incidences to the stated degrees."""
    rows = 0
    for s in (2, 3, 4, 5):
        modulus = 1 << s
        for i in range(1, 51):
            t = multiply(multiply((1, 2*i, 0, 1), (1, 0, 2, 1), modulus),
                         (1, -2*i, 0, 1), modulus)
            assert t == tuple(v % modulus for v in generator(i))
        for model in ("p5", "a5"):
            p, delta, order, n, m = sizes(model, s)
            for i in range(order):
                mat = matrix(i, s)
                a, b, c, d = mat
                assert (a*d - b*c) % modulus == 1 and encode(mat, s) == i
            counts = Counter()
            for j in range(m):
                inputs = row(model, s, j)
                assert {i // order for i in inputs} == set(range(p))
                counts.update(inputs)
            assert len(counts) == n and set(counts.values()) == {delta}
            rows += m
            print(f"Cover {model} s={s}: n={n}, m={m}, arity={p}, degree={delta}")
    print(f"Cover rows checked: {rows}")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("model", nargs="?", default="test", choices=("a5", "p5", "test"))
    cli.add_argument("s", nargs="?", type=int, help="modulus exponent")
    cli.add_argument("j", nargs="?", type=int, help="zero-based row index")
    args = cli.parse_args()
    if args.model == "test":
        if args.s is not None or args.j is not None:
            cli.error("The checks do not take additional arguments.")
        if not __debug__:
            cli.error("The finite checks require Python assertions.")
        check_boolean()
        check_routing()
        check_group()
        check_hosts()
        print("All finite checks passed.")
    else:
        if args.s is None or args.j is None:
            cli.error("Supply s and the row index j, for example p5 16 42.")
        try:
            _, _, _, n, m = sizes(args.model, args.s)
            indices = row(args.model, args.s, args.j)
        except ValueError as exc:
            cli.error(str(exc))
        print(f"n = {n}, m = {m}, j = {args.j}")
        print(*indices)


if __name__ == "__main__":
    main()
