"""Quadratic Boolean permutations whose polar tensor is one cycle.

Research checks for Kernel R. Python 3.10+ and the standard library.
Integers represent binary vectors, with coordinate 0 in the low bit.
CycleSolver handles a promised quadratic permutation given by an evaluation
function and its dimension. It does not need the hidden affine transformations.
"""
from collections import deque
from random import Random
from sys import argv


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length()-1
        x ^= low


def unit(i):
    return 1 << i


def bit(x, j):
    return (x >> j) & 1


def linear(columns, x):
    result = 0
    for i in bits(x):
        result ^= columns[i]
    return result


def echelon(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return pivots


def nullspace(width, rows):
    pivots = echelon(rows)
    for i in range(width):
        if i not in pivots:
            v = unit(i)
            for k in sorted(pivots):
                if (v & pivots[k]).bit_count() & 1:
                    v ^= unit(k)
            yield v


def inverse_matrix(cols):
    n = len(cols)
    basis = {}
    for i, v in enumerate(cols):
        b = unit(i)
        while v:
            j = v.bit_length()-1
            if j not in basis:
                basis[j] = (v, b)
                break
            t, u = basis[j]
            v, b = v ^ t, b ^ u
        if not v:
            raise ValueError("Singular matrix")
    result = []
    for i in range(n):
        v, b = unit(i), 0
        while v:
            t, u = basis[v.bit_length()-1]
            v, b = v ^ t, b ^ u
        result.append(b)
    return result


def cyclic_value(sigma, x):
    """Output i equals x[sigma[i]] XOR ((1 XOR x[i]) AND x[i+1])."""
    n = len(sigma)
    out = 0
    for i, j in enumerate(sigma):
        out |= (bit(x, j) ^ ((1 ^ bit(x, i)) & bit(x, (i+1) % n))) << i
    return out


def propagate(sigma, y, seed, start=0):
    """Propagate a guessed value. A contradiction or stalled trial gives None."""
    n = len(sigma)
    x = [-1]*n
    x[start] = seed
    todo = deque([start])
    while todo:
        j = todo.popleft()
        for i in ((j-1) % n, j):
            left, right = x[i], x[(i+1) % n]
            if left == 1 or right == 0:
                p = 0
            elif left == 0 and right == 1:
                p = 1
            else:
                continue
            k, val = sigma[i], bit(y, i) ^ p
            if x[k] == -1:
                x[k] = val
                todo.append(k)
            elif x[k] != val:
                return None
    if -1 in x:
        return None
    result = sum(b << i for i, b in enumerate(x))
    return result if cyclic_value(sigma, result) == y else None


def invert_normal(sigma, y, start=0):
    for seed in range(2):
        sol = propagate(sigma, y, seed, start)
        if sol is not None:
            return sol
    raise ValueError("Neither initial bit gave a complete verified opening")


def polar_table(n, f):
    constant = f(0)
    singles = [f(unit(i)) for i in range(n)]
    B = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            B[i][j] = B[j][i] = f(unit(i) ^ unit(j)) ^ singles[i] ^ singles[j] ^ constant
    return B


def Bvalue(B, x, y):
    return linear([linear(row, y) for row in B], x)


def derivation_equations(B):
    """Unknown T stored by columns, unknown D by rows. Arithmetic is binary."""
    n = len(B)
    for i in range(n):
        for j in range(i):
            for k in range(n):
                equation = B[i][j] << (n*n+n*k)
                for a in range(n):
                    if bit(B[a][j], k):
                        equation ^= unit(n*i+a)
                    if bit(B[i][a], k):
                        equation ^= unit(n*j+a)
                yield equation


def cycle_bases(n, f):
    """Recover input and output axes if the polar tensor is a hidden n-cycle."""
    if n < 5:
        raise ValueError("Axis recovery here uses n >= 5")
    B = polar_table(n, f)
    solutions = list(nullspace(2*n*n, derivation_equations(B)))
    if len(solutions) != n:
        raise ValueError("Unexpected dimension of the space of pairs (T,D)")
    mask = (1 << n)-1
    pieces = [[unit(i) for i in range(n)]]
    for sol in solutions:
        T = [(sol >> (i*n)) & mask for i in range(n)]
        new_pieces = []
        for basis in pieces:
            image = [linear(T, v) for v in basis]
            zero = list(echelon(a ^ v for a, v in zip(image, basis)).values())
            one = list(echelon(image).values())
            if len(zero)+len(one) != len(basis):
                raise ValueError("The eigenspace dimensions do not add up")
            new_pieces.extend(space for space in (zero, one) if space)
        pieces = new_pieces
    axes = sorted(v for space in pieces for v in space)
    if len(pieces) != n or len(echelon(axes)) != n:
        raise ValueError("Input axes were not separated")
    adjacency = {a: [b for b in axes if Bvalue(B, a, b)] for a in axes}
    if any(len(vs) != 2 for vs in adjacency.values()):
        raise ValueError("Not a cycle graph")
    U = [axes[0], adjacency[axes[0]][0]]
    while len(U) < n:
        u = next(a for a in adjacency[U[-1]] if a != U[-2])
        if u in U:
            raise ValueError("Disconnected cycle graph")
        U.append(u)
    if U[0] not in adjacency[U[-1]]:
        raise ValueError("The cycle does not close")
    W = [Bvalue(B, U[i], U[(i+1) % n]) for i in range(n)]
    if len(echelon(W)) != n:
        raise ValueError("Dependent product coefficients")
    return U, W


class CycleSolver:
    """Preprocess once, solve any number of targets. The bijection is a promise."""

    def __init__(self, n, f):
        if n < 3 or n % 2 == 0:
            raise ValueError("A simple cycle permutation requires odd n >= 3")
        self.n, self.f = n, f
        if n == 3:
            self.tiny = {f(i): i for i in range(8)}
            if len(self.tiny) != 8:
                raise ValueError("Not bijective")
            return
        U, W = cycle_bases(n, f)
        self.U, self.output_inverse = U, inverse_matrix(W)
        linear_cols = [linear(self.output_inverse, f(v) ^ f(0)) for v in U]
        self.shift = sum(bit(linear_cols[i], i) << ((i+1) % n) for i in range(n))
        offset = linear(U, self.shift)
        self.c = f(offset)
        cols = [linear(self.output_inverse, f(v ^ offset) ^ self.c) for v in U]
        sigma = []
        for i in range(n):
            row = sum(bit(cols[j], i) << j for j in range(n))
            other = row ^ unit((i+1) % n)
            if other.bit_count() != 1 or other & (unit(i) | unit((i+1) % n)):
                raise ValueError("Expected one nonincident linear position per row")
            sigma.append(other.bit_length()-1)
        if len(set(sigma)) != n:
            raise ValueError("The linear positions do not form a permutation")
        self.sigma = sigma

    def solve(self, y):
        if self.n == 3:
            return self.tiny[y]
        y0 = linear(self.output_inverse, y ^ self.c)
        x0 = invert_normal(self.sigma, y0)
        x = linear(self.U, x0 ^ self.shift)
        if self.f(x) != y:
            raise ValueError("Target check failed")
        return x


def random_basis(n, rng):
    while True:
        cols = [rng.getrandbits(n) for _ in range(n)]
        if len(echelon(cols)) == n:
            return cols


def hidden_map(sigma, rng):
    n = len(sigma)
    C, D = random_basis(n, rng), random_basis(n, rng)
    a, b = rng.getrandbits(n), rng.getrandbits(n)

    def evaluate(x):
        return linear(D, cyclic_value(sigma, linear(C, x) ^ a)) ^ b

    return evaluate


def coordinate(n, j):
    """The j-th coordinate on all 2^n inputs in bit-sliced representation."""
    if n < 3:
        return sum(bit(x, j) << x for x in range(unit(n)))
    half = unit(j)
    if half < 8:
        block = bytes([sum(bit(x, j) << x for x in range(8))])
    else:
        block = bytes(half//8) + b'\xff'*(half//8)
    return int.from_bytes(block*(unit(n)//(8*len(block))), 'little')


def all_normalized_linear_parts(n):
    """Exhaustive search, using only the translation setting L_ii to zero.

    Every permutation has balanced nonempty output parities. The prefix test
    cannot discard a permutation. It does not impose any other normal form.
    """
    xs = [coordinate(n, j) for j in range(n)]
    choices = [[(mask, (xs[i] & xs[(i+1) % n]) ^ linear(xs, mask))
                for mask in range(unit(n)) if not bit(mask, i)] for i in range(n)]

    def rec(L, span):
        i = len(L)
        if i == n:
            yield L
            return
        for mask, row in choices[i]:
            translated = [v ^ row for v in span]
            if all(w.bit_count() == unit(n-1) for w in translated):
                yield from rec(L+[mask], span+translated)
    yield from rec([], [0])


def recover_sigma(rows):
    n = len(rows)
    pivots = [a ^ unit((i+1) % n) for i, a in enumerate(rows)]
    assert len(set(pivots)) == n
    assert all(v.bit_count() == 1 for v in pivots)
    return [v.bit_length()-1 for v in pivots]


def placements(n):
    """All bijections satisfying the alternating-offset necessary condition."""
    s = []
    position = [[(i+d) % n for d in range(2, n, 2)] for i in range(n)]

    def rec(i, used):
        if i == n:
            yield s.copy()
            return
        for j in position[i]:
            if not bit(used, j):
                s.append(j)
                yield from rec(i+1, used | unit(j))
                s.pop()
    yield from rec(0, 0)


def matching_test_data(n):
    rows = []
    for S in range(1, unit(n)):
        right = (S << 1) & (unit(n)-1) | (S >> (n-1))
        if not (S & right):
            rows.append((tuple(bits(S)), S | right))
    return sorted(rows, key=lambda a: len(a[0]))


def forbidden_matching(sigma, tests):
    for edges, endpoints in tests:
        if all(bit(endpoints, sigma[i]) for i in edges):
            return True
    return False


def direct_bijection(sigma, products):
    """Compute each image word without a derivative or a matching test."""
    n = len(sigma)
    table = [0]*unit(n)
    destination = [0]*n
    for i, j in enumerate(sigma):
        destination[j] = unit(i)
    used = bytearray(unit(n))
    for x, p in enumerate(products):
        if x:
            m = x & -x
            table[x] = table[x ^ m] ^ destination[m.bit_length()-1]
        y = table[x] ^ p
        if used[y]:
            return False
        used[y] = 1
    return True


def check_forcing_all(sigma, inputs):
    # In each lane the target is F(x) and the guessed starting bit is correct.
    # known[j] records exactly the lanes whose j-th bit has been determined.
    n = len(sigma)
    full = unit(unit(n))-1
    known = [full] + [0]*(n-1)
    for _ in range(n):
        before = known.copy()
        for i, j in enumerate(sigma):
            r = (i+1) % n
            known[j] |= ((known[i] & inputs[i]) | (known[r] & ~inputs[r]) |
                         (known[i] & known[r]))
        if known == before:
            break
    assert all(c == full for c in known)


def check_normal_forms():
    for n, count in ((3, 1), (4, 0), (5, 2)):
        all_L = list(all_normalized_linear_parts(n))
        assert len(all_L) == count
        for L in all_L:
            sigma = recover_sigma(L)
            for x in range(unit(n)):
                y = sum(((x & a).bit_count() % 2 ^ (bit(x, i) & bit(x, (i+1) % n))) << i
                        for i, a in enumerate(L))
                assert cyclic_value(sigma, x) == y
                assert invert_normal(sigma, y) == x
        print(f"Dimension {n}: {count} normalized permutations among 2^{n*(n-1)} linear parts.")


def check_placements(extended=False):
    totals = [(3, 1, 1), (5, 2, 2), (7, 31, 9), (9, 484, 56), (11, 13909, 442)]
    if extended:
        totals.append((13, 528950, 4084))
    families = {}
    for n, count, accepted in totals:
        inputs = [coordinate(n, j) for j in range(n)]
        products = [(~x) & ((x >> 1) | ((x & 1) << (n-1))) for x in range(unit(n))]
        tests = matching_test_data(n)
        solutions, examined = [], 0
        for sigma in placements(n):
            examined += 1
            ok = not forbidden_matching(sigma, tests)
            # At 13, avoid the expense of full tables for rejected placements.
            if n <= 11 or ok:
                assert direct_bijection(sigma, products) == ok
            if ok:
                solutions.append(sigma)
                check_forcing_all(sigma, inputs)
                if n <= 9:
                    for x in range(unit(n)):
                        assert invert_normal(sigma, cyclic_value(sigma, x)) == x
        assert (examined, len(solutions)) == (count, accepted)
        families[n] = solutions
        print(f"Dimension {n}: {examined:,} placements, {accepted:,} permutations, "
              f"{accepted*unit(n):,} correct-seed propagation cases.")
    return families


def check_disguises(families):
    rng = Random(851207)
    transforms, trials = 0, 0
    for n, reps in [(3, 4), (5, 12), (7, 12), (9, 12), (11, 12), (15, 5), (21, 3), (31, 2)]:
        for _ in range(reps):
            if n in families:
                sigma = rng.choice(families[n])
            else:
                sigma = [(j+2) % n for j in range(n)]
            f = hidden_map(sigma, rng)
            solver = CycleSolver(n, f)
            for x in (range(unit(n)) if n <= 7 else (rng.getrandbits(n) for _ in range(64))):
                assert solver.solve(f(x)) == x
                trials += 1
            transforms += 1
    print(f"Hidden cycles: {transforms} random affine disguises, {trials:,} inversions, dimensions 3 to 31.")


# Bonus case. A general simple graph with a signed product and a separate
# pivot bit in each row. Pinning a set of vertices meeting all cycles suffices.
# Each row is (pivot, u, v, complement-u, complement-v, output-constant).
def signed_value(rows, x):
    return sum((bit(x, p) ^ ((bit(x, a) ^ s) & (bit(x, b) ^ t)) ^ c) << i
               for i, (p, a, b, s, t, c) in enumerate(rows))


def feedback_vertices(n, rows):
    """Choose one endpoint of each edge outside a spanning forest."""
    parent = list(range(n))
    height = [0]*n

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    cut = set()
    for _, a, b, *_ in rows:
        i, j = find(a), find(b)
        if i == j:
            cut.add(a)
        else:
            if height[i] < height[j]:
                i, j = j, i
            parent[j] = i
            if height[i] == height[j]:
                height[i] += 1
    return sorted(cut)


def signed_inverse(rows, y):
    n = len(rows)
    adj = [[] for _ in range(n)]
    for i, (_, a, b, *_) in enumerate(rows):
        adj[a].append(i)
        adj[b].append(i)
    cut = feedback_vertices(n, rows)
    for guess in range(unit(len(cut))):
        x = [-1]*n
        for k, a in enumerate(cut):
            x[a] = bit(guess, k)
        queue = deque(cut)
        valid = True
        while queue and valid:
            for i in adj[queue.popleft()]:
                p, a, b, s, t, c = rows[i]
                if x[a] == s or x[b] == t:
                    v = 0
                elif x[a] >= 0 and x[b] >= 0:
                    v = 1
                else:
                    continue
                actual = bit(y, i) ^ c ^ v
                if x[p] == -1:
                    x[p] = actual
                    queue.append(p)
                elif x[p] != actual:
                    valid = False
                    break
        if valid and -1 not in x:
            result = sum(b << i for i, b in enumerate(x))
            if signed_value(rows, result) == y:
                return result
    raise ValueError("No complete verified solution")


def check_signed():
    from itertools import permutations
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (0, 4)]
    legal = [p for p in permutations(range(5)) if all(j not in e for j, e in zip(p, edges))]
    count = 0
    for pivots in legal:
        for flags in range(1024):
            rows = [(p, a, b, bit(flags, 2*i), bit(flags, 2*i+1), 0)
                    for i, (p, (a, b)) in enumerate(zip(pivots, edges))]
            if len({signed_value(rows, x) for x in range(32)}) != 32:
                continue
            assert len(feedback_vertices(5, rows)) == 1
            for x in range(32):
                assert signed_inverse(rows, signed_value(rows, x)) == x
            count += 1
    assert count > 0
    print(f"Triangle with two leaves: {1024*len(legal):,} signed placements, "
          f"{count:,} bijections, {32*count:,} inversions.")


def check_kernel(families):
    """Optional integration with the companion compiler."""
    from pathlib import Path
    from runpy import run_path
    kr = run_path(str(Path(__file__).with_name("quadratic_switch.py")))
    rng = Random(850327)
    count, maximum = 0, 0
    for n in (5, 7, 9, 11):
        for _ in range(3):
            f = hidden_map(rng.choice(families[n]), rng)
            B = polar_table(n, f)
            terms = [[] for _ in range(n)]
            for i in range(n):
                for j in bits(f(unit(i)) ^ f(0)):
                    terms[j].append((i,))
                for h in range(i):
                    for j in bits(B[i][h]):
                        terms[j].append((h, i))
            for doubled in (False, True):
                host = kr["compile_host"](terms, doubled)
                kr["check_shape"](host)
                maximum = max(maximum, host.N)
                def evaluate(x):
                    return kr["pack"](kr["qvalue"](host.q, kr["unpack"](x, n)))
                solver = CycleSolver(n, evaluate)
                for z in range(2):
                    for _ in range(8):
                        s = [z] + [rng.getrandbits(1) for _ in range(host.N-1)]
                        target = kr["pack"](host.target(s))
                        x2 = solver.solve(target)
                        out = host.public(s)
                        opp = host.assemble_opposite(s, out, kr["unpack"](x2, n))
                        assert opp[0] == 1-z and host.public(opp) == out
                        assert evaluate(x2) == target
                        count += 1
    print(f"Kernel R: {count} switches with both pins and both output lengths, "
          f"up to {maximum:,} positions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check_normal_forms()
    found = check_placements(extended="--full" in argv)
    check_disguises(found)
    check_signed()
    if "--kernel" in argv:
        check_kernel(found)
    print("All checks passed. These are mathematical test cases, not a claim of security.")
