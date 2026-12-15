"""Finite checks for linear.tex. Run with Python 3.10+ and the companion scripts."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

from check_choices import gf8_mul
from check_setup import solutions
from check_walk import neighbour


def walk_decoding():
    """Enumerate walks, including partial labels and untested suffixes."""
    vertices = list(product(range(2), repeat=2))
    prefixes = decoded = cases = 0
    for earlier, stride, interval, threshold in (
            (0, 1, 3, 2), (1, 1, 4, 3), (2, 2, 2, 2), (3, 1, 4, 3)):
        # The earlier word is fixed throughout each count. Remove an overly
        # dense bad set in the first case, as happens in the rank decoder.
        raw = [{vertices[(earlier + t) % 4]} for t in range(interval)]
        if earlier == 0:
            raw[1] = set(vertices[:3])
        if earlier == 3:
            raw = [{vertices[i]} for i in (0, 1, 3, 2)]
        sets = [s if len(s) <= 1 else set() for s in raw]
        flags = {i * stride: bad for i, bad in enumerate(sets)}

        def hit(t, v):
            return int(v in flags.get(t, ()))

        def flag(word):
            v = word[:2]
            count = hit(0, v)
            for t in range(1, 4):
                first = 2 + 4*(t-1)
                label = sum(word[first+j] << j for j in range(4))
                v = neighbour(*v, label, 2)
                count += hit(t, v)
            return count >= threshold

        @cache
        def completions(prefix):
            mass = Counter()
            for v in vertices:
                if prefix[:2] == v[:len(prefix)]:
                    mass[v, hit(0, v)] += 1
            for t in range(1, 4):
                step = 2 + 4*(t-1)
                fixed = prefix[step:step+4]
                nxt = Counter()
                for (v, count), ways in mass.items():
                    for label in range(16):
                        if any((label >> j) & 1 != bit for j, bit in enumerate(fixed)):
                            continue
                        w = neighbour(*v, label, 2)
                        nxt[w, min(threshold, count + hit(t, w))] += ways
                mass = nxt
            return sum(value for (_, count), value in mass.items() if count == threshold)

        def decode(index):
            if not 0 <= index < completions(()):
                return None
            prefix = ()
            for _ in range(14):
                left = completions(prefix + (0,))
                if index < left:
                    prefix += (0,)
                else:
                    index -= left
                    prefix += (1,)
            assert index == 0
            return prefix

        marked = [word for word in product(range(2), repeat=14) if flag(word)]
        brute = Counter(word[:j] for word in marked for j in range(15))
        for j in range(15):
            for prefix in product(range(2), repeat=j):
                assert completions(prefix) == brute[prefix]
                prefixes += 1
        # In case 1 the two disjoint pairs of consecutive targets each
        # differ in two coordinates. No one-step move can hit both.
        assert bool(marked) == (earlier != 1)
        assert decode(len(marked)) is None
        for index, word in enumerate(marked):
            assert decode(index) == word
            decoded += 1
        cases += 1
    print(f"{prefixes} prefix counts and {decoded} flagged words agree in {cases} walks.")


def hashing():
    """Verify exact pair probabilities, affine counts and the variance calculation."""
    n = 4
    inputs = range(1 << n)
    vertices = list(product(range(8), repeat=3))

    def polynomial(x, a):
        value = 0
        for i in reversed(range(n)):
            value = gf8_mul(value, a) ^ ((x >> i) & 1)
        return value

    def hashed(x, a, b, c):
        return (gf8_mul(polynomial(x, a), b) ^ c) & 3

    tables = [tuple(hashed(x, *v) for x in inputs) for v in vertices]
    pairs = counts = moments = 0
    for x in inputs:
        assert Counter(row[x] for row in tables) == {j: 128 for j in range(4)}
        for z in range(x):
            equal = sum(polynomial(x, a) == polynomial(z, a) for a in range(8))
            assert equal <= n-1
            freq = Counter((row[x], row[z]) for row in tables)
            for i, j in product(range(4), repeat=2):
                assert freq[i, j] == (8-equal)*4 + 16*equal*int(i == j)
            pairs += 1
    for mask, rhs in ((0, 1), (0, 0), (3, 0), (5, 1), (9, 0), (15, 1)):
        subset = [x for x in inputs if (mask & x).bit_count() % 2 == rhs]
        for target in range(4):
            observed = []
            for row in tables:
                eqs = [(mask, rhs)]
                for j in range(2):
                    coeffs = sum((((row[1 << i] ^ row[0]) >> j) & 1) << i
                                 for i in range(n))
                    eqs.append((coeffs, ((target ^ row[0]) >> j) & 1))
                size = sum(row[x] == target for x in subset)
                assert solutions(n, eqs) == size
                observed.append(size)
                counts += 1
            mean = Fraction(len(subset), 4)
            assert sum(observed) == mean * len(tables)
            var = sum((x-mean)**2 for x in observed) / len(tables)
            assert var <= mean + Fraction(4*n, 8)*mean**2
            moments += 1
    print(f"All {pairs} input pairs, {counts} affine counts and {moments} moments verified.")


def capped_targets():
    """A two-leaf toy example. Discarding a group may depend on the leaf."""
    groups = range(4)
    examples = 0
    # Denominator eight. Each leaf has expected group counts of two.
    laws = [p for p in product(range(5), repeat=4) if sum(p) == 8]
    for p, q in product(laws, repeat=2):
        for i, j in product(groups, repeat=2):
            scaled = [int(g != i)*p[g] + int(g != j)*q[g] for g in groups]
            shortage = sum(max(0, 4-x) for x in scaled)
            tv = sum(abs(x-2) for x in p+q) // 2
            assert shortage <= 4 + tv
            # Extraneous solutions in an unsuccessful group can only help.
            assert sum(min(4, x+int(g == i)) for g, x in enumerate(scaled)) >= 16-shortage
            examples += 1
    print(f"Capped group targets verified for {examples} pairs of laws and discarded groups.")


def lengths():
    """Check truncation, step indexing, common multiplicities and code budgets."""
    checks = 0
    for D in (90, 160, 300, 641, 1000):
        n = 1 << D
        plans = []
        for j in (1, 2, 10, D // 3, D // 2, 2*D // 3):
            k = n >> j
            U = k * (j+2)
            # Vary the number of stages to exercise the floor in v.
            l = 4 + j.bit_length()
            v = max(U, (n + l**4-1) // l**4)
            P = 1 << (16*v*128*l*l - 1).bit_length()
            plans.append((k, l, U, v, P))
        N = max(max(row[-1] for row in plans), n*16*64)
        Q = [max(p for _, l, _, _, p in plans if l >= i)
             for i in range(1, max(row[1] for row in plans)+1)]
        for k, l, U, v, P in plans:
            assert N % P == 0 and P <= min(Q[:l])
            assert all(P >= 16*v*128*i*i for i in range(1, l+1))
            assert 4*U + min(n, v) <= 16*v
            g = (2*(k+2)-1).bit_length()
            h = ((n-1)//(2*g)).bit_length()
            loss = ((128*2*g*N*64**3-1)//n).bit_length()
            assert 128*64**3*N <= 1 << (h+loss)
            assert 1 <= h <= n-k and 0 < loss < k
            checks += 1
    print(f"Common walk positions and final hash budgets verified in {checks} examples.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    walk_decoding()
    hashing()
    capped_targets()
    lengths()
