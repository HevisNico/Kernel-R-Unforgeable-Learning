"""Finite checks for the test bench. Standard library only, Python 3.10+.

Part A replays the window host of Section 3: on a host that contains the
n - 8 window rows (j, ..., j + 8), eight seed letters and propagation recover
the whole hidden word, and the expansion event fails on two window rows.

Part B replays Section 4.2: the derived-word predicate depends essentially on
every witness letter and every output, using an iterated commutator that is
nonconstant on A5.

Run with assertions enabled:  python3 -B checks/check_bench.py
"""
from itertools import permutations
from random import Random

# ---------------------------------------------------------------- A5 ------
E = (0, 1, 2, 3, 4)


def even(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i + 1:]) % 2 == 0


G = tuple(p for p in permutations(range(5)) if even(p))
INDEX = {g: i for i, g in enumerate(G)}


def mul(p, q):
    """(p q)(x) = p(q(x))."""
    return tuple(p[q[x]] for x in range(5))


def inv(p):
    r = [0] * 5
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def prod(letters):
    acc = E
    for g in letters:
        acc = mul(acc, g)
    return acc


assert len(G) == 60


# ------------------------------------------------- Part A: window host ----
def balanced_word(n, rng):
    assert n % 60 == 0
    word = [g for g in G for _ in range(n // 60)]
    rng.shuffle(word)
    return word


def window_host(n, t, rng):
    """t random ordered nine-tuples of distinct positions, then the windows."""
    rows = [tuple(rng.sample(range(n), 9)) for _ in range(t)]
    windows = [tuple(range(j, j + 9)) for j in range(n - 8)]
    return rows + windows, windows


def outputs(host, word):
    return [prod(word[p] for p in row) for row in host]


def propagate(seeds, windows, values, n):
    """Seeds are z_0..z_7. The window (j..j+8) gives z_{j+8}.

    Returns the word and the number of native binary gates used, counting
    each multiplication by a letter or an inverse as one gate.
    """
    z = list(seeds) + [None] * (n - 8)
    gates = 7                      # prefix P_0 = z_0 ... z_7
    pref = prod(seeds)
    for j, y in enumerate(values):
        z[j + 8] = mul(inv(pref), y)            # one gate
        gates += 1
        if j + 9 < n:
            pref = mul(mul(inv(z[j]), pref), z[j + 8])   # two gates
            gates += 2
    return z, gates


def consistent(host, ys, word):
    return all(prod(word[p] for p in row) == y for row, y in zip(host, ys))


def is_balanced(word):
    counts = {}
    for g in word:
        counts[g] = counts.get(g, 0) + 1
    return len(counts) == 60 and len(set(counts.values())) == 1


def part_a(rng):
    lines = []
    total_single = total_random = 0
    for n in (60, 120, 180):
        t = 3 * n
        for trial in range(10):
            word = balanced_word(n, rng)
            host, windows = window_host(n, t, rng)
            ys = outputs(host, word)
            wvals = ys[t:]
            rec, gates = propagate(word[:8], windows, wvals, n)
            assert rec == word
            assert consistent(host, ys, rec) and is_balanced(rec)
            assert gates == 7 + (n - 8) + 2 * (n - 9)
            # every change of one seed letter is rejected by the rows
            for k in range(8):
                for g in G:
                    if g == word[k]:
                        continue
                    seeds = list(word[:8])
                    seeds[k] = g
                    cand, _ = propagate(seeds, windows, wvals, n)
                    assert not consistent(host, ys, cand)
                    total_single += 1
            # random seed tuples are rejected too
            for _ in range(200):
                seeds = [rng.choice(G) for _ in range(8)]
                if seeds == word[:8]:
                    continue
                cand, _ = propagate(seeds, windows, wvals, n)
                assert not consistent(host, ys, cand)
                total_random += 1
            # expansion fails on two consecutive window rows
            visited = set(windows[0]) | set(windows[1])
            assert len(visited) == 10 < 6 * 2
        lines.append(f"n={n}: 10 hosts with t={t} random rows and {n - 8} windows; "
                     f"word recovered from the true seeds with {7 + 3 * (n - 8) - 2} "
                     f"native gates; two windows visit 10 positions < 12")
    lines.append(f"rejected seed changes: {total_single} single-letter, "
                 f"{total_random} random tuples; none consistent with all rows")
    return lines


# ------------------------------------- Part B: derived-word predicate ----
U = (0, 2, 3, 1, 4)        # the 3-cycle (2 3 4) on points 1..5, written on 0..4
assert U in INDEX


def comm(x, y, op):
    return op(op(op(x, y), inv(x)), inv(y))


def phi(x, op, depth=6):
    for _ in range(depth):
        x = comm(x, U, op)
    return x


def mul_rev(p, q):
    """The other convention: (p q)(x) = q(p(x))."""
    return mul(q, p)


def part_b(rng):
    lines = []
    for name, op in (("p(q(x))", mul), ("q(p(x))", mul_rev)):
        image = {phi(x, op) for x in G}
        assert phi(E, op) == E and len(image) > 1
        lines.append(f"convention {name}: sixfold commutator with (2 3 4) "
                     f"has image of size {len(image)} on A5, Phi(e)=e")
    op = mul
    # small host: n letters, m ordered scopes of 9 distinct letters
    n, m = 18, 40
    witnesses = 0
    for trial in range(20):
        host = [tuple(rng.sample(range(n), 9)) for _ in range(m)]
        covered = set(v for row in host for v in row)
        z = [rng.choice(G) for _ in range(n)]
        y = [phi(prod(z[p] for p in row), op) for row in host]

        def pred(zz, yy):
            return all(phi(prod(zz[p] for p in row), op) == t
                       for row, t in zip(host, yy))

        assert pred(z, y)
        for j in range(m):              # every output is essential
            yy = list(y)
            yy[j] = mul(y[j], U)
            assert not pred(z, yy)
            witnesses += 1
        for v in covered:               # every covered letter is essential
            found = False
            for g in G:
                zz = list(z)
                zz[v] = g
                if not pred(zz, y):
                    found = True
                    break
            assert found
            witnesses += 1
    lines.append(f"derived-word predicate on 20 hosts (n={n}, m={m}, nine-letter "
                 f"scopes): {witnesses} essential inputs certified by a flip")
    return lines


if __name__ == "__main__":
    rng = Random(20261213)
    out = ["Part A: window host"] + part_a(rng) + ["Part B: derived word"] + part_b(rng)
    print("\n".join(out))
    print("all checks passed")
