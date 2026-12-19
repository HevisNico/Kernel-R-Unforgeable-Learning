"""Independent finite checks for arrow.tex. Python 3.10+ without dependencies."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, fsum, isclose, log2

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")


def close(x, y):
    assert isclose(x, y, rel_tol=2e-10, abs_tol=2e-10), (x, y)


def h2(p):
    return -p * log2(p) - (1 - p) * log2(1 - p)


def rotate(x):
    return ((x & 15) << 2) | (x >> 4)


def six_sites():
    # Build noise by enumerating the common bit and the independent flips.
    q = Counter()
    for b, i, j in product(range(2), repeat=3):
        q[3*b ^ i ^ (2*j)] += 31**(2-i-j)
    assert sum(q.values()) == 2048 and q[1] + q[2] == 124
    noise = [q[x & 3] * q[(x >> 2) & 3] * q[x >> 4] for x in range(64)]
    den = sum(noise)
    rev = [[noise[x ^ y] for y in range(64)] for x in range(64)]
    cyc = [[noise[rotate(x) ^ y] for y in range(64)] for x in range(64)]
    assert all(rev[x][y] == rev[y][x] for x in range(64) for y in range(64))
    for matrix in (rev, cyc):
        for row in matrix + list(zip(*matrix)):
            assert sum(row) == den
            for i in range(6):
                assert 2*sum(w for x, w in enumerate(row) if x >> i & 1) == den
        for t in range(3):
            for x, y in product(range(64), repeat=2):
                a, b = x, y
                for _ in range(t):
                    a, b = rotate(a), rotate(b)
                assert cyc[a][rotate(b)] == rev[x][y]

    # Sum all hidden states, keeping just one selected bit per frame.
    for i, j, k in product(range(6), repeat=3):
        masses = [0]*8
        for y in range(64):
            before = [0, 0]
            after = [0, 0]
            for z in range(64):
                before[z >> i & 1] += cyc[z][y]
                after[z >> k & 1] += cyc[y][z]
            for a, c in product(range(2), repeat=2):
                masses[a + 2*(y >> j & 1) + 4*c] += before[a]*after[c]
        assert masses == [8 * den**2]*8
    forward = reverse = 0
    ep = info = 0.0
    for x, y in product(range(64), repeat=2):
        mass = cyc[x][y]
        p = mass/(64*den)
        ep += p * log2(mass/cyc[y][x])
        info += p * log2(64*mass/den)
        if ((x ^ (y >> 2)) & 3).bit_count() % 2:
            forward += mass
            reverse += cyc[y][x]
    e = Q(31, 512)
    assert Q(forward, 64*den) == e and Q(reverse, 64*den) == Q(1, 2)
    close(ep, 3 * (0.5-e) * log2((1-e)/e))
    close(info, 3 * (1-h2(e)))
    print("Six sites, single-sensor three-frame events       1728 uniform")
    print(f"Six sites, predictive information per step       {info:.9f} bits")
    print(f"Six sites, direction divergence per step         {ep:.9f} bits")


def local_path():
    # Nonuniform stationary law with a shift, shared AND noise and final flips.
    # The left shift of the site labels drops the initial condition in n steps.
    n = 6
    states = range(1 << n)
    noise = [0]*len(states)
    for u in states:
        for flip in states:
            noise[(u & (u >> 1)) ^ flip] += 7**(n-flip.bit_count())
    den = sum(noise)
    kernel = [[noise[(x >> 1) ^ y] for y in states] for x in states]
    for row in kernel:
        for i in range(n):
            assert all(row[y ^ (1 << i)] <= 7 * row[y] for y in states)
    pi = [int(x == 0) for x in states]
    for _ in range(n):
        pi = [sum(a*b for a, b in zip(pi, col)) for col in zip(*kernel)]
    assert sum(pi) == den**n and min(pi) > 0 and min(pi) < max(pi)
    joint = [[pi[x]*kernel[x][y] for y in states] for x in states]
    assert all(sum(col) == pi[y]*den for y, col in enumerate(zip(*joint)))
    weights = [joint[x][y]/den**(n+1) for x in states for y in states]
    full = [log2(kernel[x][y]/den) for x in states for y in states]
    ep = fsum(joint[x][y]/den**(n+1) * log2(joint[x][y]/joint[y][x])
              for x in states for y in states)
    entropy = -fsum(w * z for w, z in zip(weights, full))
    assert ep > 0

    # Recover all 21 interval tables from their stationary pair marginals.
    table = {}
    for i, j in combinations(range(n+1), 2):
        block = (1 << j) - (1 << i)
        interior = block
        if i > 0:
            interior &= ~(1 << i)
        if j < n:
            interior &= ~(1 << (j-1))
        counts = Counter()
        base = Counter()
        for x, y in product(states, repeat=2):
            counts[x & block, y & interior] += joint[x][y]
            base[x & block] += joint[x][y]
        logs = [log2(counts[x & block, y & interior]/base[x & block])
                for x in states for y in states]
        table[i, j] = interior.bit_count(), logs

    objectives = 0
    for cuts in range(1 << (n-1)):
        ends = [0] + [i+1 for i in range(n-1) if cuts >> i & 1] + [n]
        panels = [table[i, j] for i, j in zip(ends, ends[1:])]
        b = n - sum(length for length, _ in panels)
        log_a = list(map(sum, zip(*(logs for _, logs in panels))))
        assert b <= 2 * cuts.bit_count()
        assert all(-3*b-1e-10 <= f-a <= 1e-10 for f, a in zip(full, log_a))
        f = [log_a[x*64+y] - log_a[y*64+x] for x in states for y in states]
        h_local = -fsum(w*a for w, a in zip(weights, log_a))
        s_local = fsum(w*z for w, z in zip(weights, f))
        assert -1e-10 <= entropy-h_local <= b + 1e-10
        assert abs(ep-s_local) <= 3*b + 1e-10

        # Evaluate an admissible dual objective in (7) by a transfer matrix.
        # E_rev 2^F = E_forward 2^(-F) because the score is antisymmetric.
        transfer = [[kernel[x][y]/den * 2.0**(-f[x*64+y]) for y in states]
                    for x in states]
        vec = [1.0]*64
        log_scale = 0.0
        for t in range(1, 65):
            vec = [sum(a*v for a, v in zip(row, vec)) for row in transfer]
            scale = max(vec)
            log_scale += log2(scale)
            vec = [v/scale for v in vec]
            if t in (1, 4, 16, 64):
                log_mgf = log_scale + log2(sum(p*v for p, v in zip(pi, vec))/sum(pi))
                score = s_local - log_mgf/t
                assert -1e-9 <= ep-score <= 6*b + 3*n/t + 1e-9
                objectives += 1
    print("Nonuniform path, partitions and transition pairs 32 and 131072")
    print(f"Path variational objectives, four horizons       {objectives}")


def sparse_rows():
    # All local binary matrices on a four-cycle. Each row has three allowed columns.
    neighborhoods = [15 ^ (1 << ((i+2) % 4)) for i in range(4)]
    options = [[x for x in range(16) if x & hood == x] for hood in neighborhoods]
    zero = Counter()
    cases = 0
    for rows in product(*options):
        deleted = 0
        dependent = []
        for mask in range(1, 16):
            indices = [i for i in range(4) if mask >> i & 1]
            total = 0
            for i in indices:
                total ^= rows[i]
            if not total:
                zero[mask] += 1
                dependent.append(mask)
                if len(indices) <= 3:
                    deleted |= 1 << min(indices)
        assert all(mask & deleted for mask in dependent if mask.bit_count() <= 3)
        cases += 1
    for mask in range(1, 16):
        hood = 0
        for i in range(4):
            if mask >> i & 1:
                hood |= neighborhoods[i]
        assert zero[mask] * (1 << hood.bit_count()) == cases
    print(f"Four-cycle matrices, exact dependence counts     {cases} matrices")


def parity_paths():
    for m in range(2, 11):
        noise = Counter()
        for seed in range(1 << (m-1)):
            for e in range(2):
                word = seed ^ (seed << 1) ^ (e << (m-1))
                noise[word] += 1 if e else 31
        assert len(noise) == 1 << m
        for x in noise:
            for i in range(m):
                assert noise[x] + noise[x ^ (1 << i)] == 32
        total = sum(noise.values())
        j = fsum((p/total - 2**(-m)) * log2(p*2**m/total) for p in noise.values())
        close(j, (0.5 - 1/32) * log2(31))
    print("Interleaved path parity laws                     lengths 2 to 10")


def device():
    # Evaluate all 64 affine words on five bits, independently of a generator matrix.
    words = [sum((((x & u).bit_count()+b) % 2) << x for x in range(32))
             for u, b in product(range(32), range(2))]
    assert min((a ^ b).bit_count() for a, b in combinations(words, 2)) == 16
    tests = 0
    for size in (1, 2, 3):
        for indices in combinations(range(32), size):
            mask = sum(1 << i for i in indices)
            counts = Counter(w & mask for w in words)
            assert len(counts) == 1 << size and set(counts.values()) == {64 >> size}
            tests += 1
    assert all((w & 15).bit_count() % 2 == 0 for w in words)
    balls = set()
    for w in words:
        for size in range(3):
            for indices in combinations(range(32), size):
                out = w ^ sum(1 << i for i in indices)
                assert out not in balls
                balls.add(out)
    assert len(balls) == 64 * 529
    v = Q(len(balls), 1 << 32)
    u = sum(Q(comb(32, i)*31**(32-i), 32**32) for i in range(3, 33))
    four = (2-Q(15, 16)**4)/4
    one = (u+v)/2
    all_groups = (u**3+3*v)/2
    assert one < Q(387, 10000) and all_groups < Q(25, 100000)
    print(f"96 sites, uniform projections in one group       {tests}")
    print(f"Distinct words within distance two               {len(balls)}")
    print(f"Direction error, four-site parity test           {float(four):.9f}")
    print(f"Direction error bound, one group                 {float(one):.9f}")
    print(f"Direction error bound, three groups              {float(all_groups):.9f}")


if __name__ == "__main__":
    six_sites()
    local_path()
    sparse_rows()
    parity_paths()
    device()
    print("All checks passed.")
