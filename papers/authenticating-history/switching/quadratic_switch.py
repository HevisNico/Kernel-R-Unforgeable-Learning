"""Kernel R. Quadratic permutation inversion and switching the pin.

Run with Python 3.10+ and assertions enabled. Standard library only.
A word is a list of bits, or a list of Python integers in bit-sliced mode.
The compiler handles arbitrary dimensions. Small inverse tables occur only
in the finite checks. No cryptographic hardness is assumed by these tests.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from random import Random


CORE = [(0, 1, 2, 3, 4), (0, 1, 3, 4, 5), (0, 2, 4, 3, 5),
        (1, 2, 3, 4, 5), (1, 4, 5, 0, 2)]


def p5(row, s):
    a, b, c, u, v = row
    return s[a] ^ s[b] ^ s[c] ^ (s[u] & s[v])


def xor(values):
    out = 0
    for v in values:
        out ^= v
    return out


def term_value(term, x):
    return x[term[0]] if len(term) == 1 else x[term[0]] & x[term[1]]


def qvalue(q, x):
    return [xor(term_value(term, x) for term in poly) for poly in q]


def t(i):
    return 2 if i == 0 else 4+2*i


def w(i):
    return 0 if i == -1 else 5+2*i


def edge(i, j):
    return (w(i), w(i-2), t(j), t(i), w(i-1))


@dataclass
class Host:
    q: tuple
    L: int
    N: int
    rows: list
    paths: list
    controls: list
    doubled: bool

    @property
    def start(self):
        return 2*self.L+6

    def data(self, s):
        return s[self.start:self.start+len(self.q)]

    def public(self, s):
        return [p5(row, s) for row in self.rows]

    def delta(self, s, one=1):
        return [xor(s[pos] for pos in controls) ^ (one if len(poly) % 2 else 0)
                for controls, poly in zip(self.controls, self.q)]

    def target(self, s, one=1):
        return [a ^ b for a, b in zip(qvalue(self.q, self.data(s)), self.delta(s, one))]

    def plant(self, s, target, one=1):
        """Overwrite one independent control per coordinate to set Q(x') = target."""
        s = list(s)
        for group, actual, wanted in zip(self.controls, self.target(s, one), target, strict=True):
            s[group[0]] ^= actual ^ wanted
        return s

    def assemble_opposite(self, source, public, new_data, one=1):
        """Use a supplied inverse answer, reconstruct the unique other opening."""
        z = source[0] ^ one
        f, g, h, j, k = public[:5]
        b = z ^ g ^ j
        A, B, C, D = f ^ z ^ b, g ^ z, h ^ z ^ b, k ^ (z & b)
        r = B ^ D ^ C
        e = A ^ D ^ C ^ (C & r)
        c = r ^ ((one ^ C) & e)
        d = C ^ (c & e)
        a = D ^ d ^ e
        sol = [z, a, b, c, d, e] + [0]*(self.N-6)
        for index in range(5, self.start-1):
            # One fresh position is introduced linearly at each step.
            sol[index+1] = p5(self.rows[index], sol) ^ public[index]
        sol[self.start:self.start+len(self.q)] = new_data
        for path in self.paths:
            for index in path[:-1]:
                row = self.rows[index]
                sol[row[1]] = public[index] ^ p5(row, sol)
        return sol


def compile_host(q, doubled=True):
    """Compile a zero-constant quadratic ANF. Bijectivity of q is a promise.

    q[i] is a sequence of distinct unary or binary monomials. Each monomial
    lists zero-based data indices, in strictly increasing order.
    """
    q = tuple(tuple(tuple(term) for term in poly) for poly in q)
    d = len(q)
    if not d or any(not p or len(set(p)) != len(p) for p in q):
        raise ValueError("Each component must be nonempty and reduced.")
    terms = [term for poly in q for term in poly]
    for term in terms:
        if (len(term) not in (1, 2) or tuple(sorted(set(term))) != term
                or min(term) < 0 or max(term) >= d):
            raise ValueError("Expected distinct data positions in increasing order.")
    M = len(terms)
    singles = sum(len(term) == 1 for term in terms)
    ports = 5*d+M+singles
    size_tail = 7+d+M
    L = max(ports, size_tail)
    start = 6+2*L
    N = start+d+M
    rows = CORE.copy()
    for i in range(1, L+1):
        rows.append((t(1), 1, 2, 3, 4) if i == 1 else edge(i-1, i))
        rows.append(edge(i, i-1))
    available = iter(t(i) for i in range(1, L+1))
    used = start+d
    paths, controls = [], []
    for poly in q:
        A, B, C, D, E = (next(available) for _ in range(5))
        control = [C, D]
        chain = [A] + list(range(used, used+len(poly))) + [B]
        used += len(poly)
        before = len(rows)
        rows.append((chain[0], chain[1], E, C, D))
        for j, monomial in enumerate(poly, 1):
            if len(monomial) == 1:
                P, R = next(available), next(available)
                control.extend([P, R])
                tail = (start+monomial[0], P, R)
            else:
                tail = (next(available), start+monomial[0], start+monomial[1])
            rows.append((chain[j], chain[j+1], *tail))
        paths.append(range(before, len(rows)))
        controls.append(control)
    assert used == N and len(rows) == N-1
    if doubled:
        for offset, count in [(2, L), (3, L), (4, size_tail)]:
            for i in range(1, count+1):
                rows.append(edge(i, 1+(i-1+offset) % L))
    return Host(q, L, N, rows, paths, controls, doubled)


def check_shape(host):
    rows = host.rows
    assert len(rows) == (2*host.N if host.doubled else host.N-1)
    assert all(len(set(row)) == 5 for row in rows)
    assert len({frozenset(row) for row in rows}) == len(rows)
    degrees = Counter(v for row in rows for v in row)
    assert set(degrees) == set(range(host.N))
    expected = Counter(i for poly in host.q for term in poly for i in term)
    for i in range(len(host.q)):
        assert degrees[host.start+i] == expected[i]
    assert max(degrees.values()) <= max(15, max(expected.values()))
    return max(degrees.values())


def unpack(n, d):
    return [(n >> i) & 1 for i in range(d)]


def pack(bits):
    return sum(value << i for i, value in enumerate(bits))


def inverse_table(q):
    d = len(q)
    table = [None]*(1 << d)
    for x in range(1 << d):
        y = pack(qvalue(q, unpack(x, d)))
        assert table[y] is None
        table[y] = x
    return table


def anf(perm, d):
    # Boolean Mobius transform in the square-free basis.
    coeff = list(perm)
    for i in range(d):
        for mask in range(1 << d):
            if mask & (1 << i):
                coeff[mask] ^= coeff[mask ^ (1 << i)]
    assert not coeff[0]
    assert all(not c or mask.bit_count() <= 2 for mask, c in enumerate(coeff))
    return tuple(tuple(tuple(i for i in range(d) if mask & (1 << i))
                       for mask in range(1, 1 << d) if coeff[mask] & (1 << j))
                 for j in range(d))


def slice_bit(j, size):
    """Bit j of all integers in range(size), packed into a Python integer."""
    half = 1 << j
    if half < 8:
        unit = bytes([sum(((k >> j) & 1) << k for k in range(8))])
    else:
        unit = bytes(half//8) + bytes([255])*(half//8)
    assert size % (8*len(unit)) == 0
    return int.from_bytes(unit*(size//(8*len(unit))), 'little')


def verify_planted(host, raw, target, correct, one):
    s = host.plant(raw, target, one)
    assert host.target(s, one) == target
    assert host.data(s) == host.data(raw)
    y = host.public(s)
    alt = host.assemble_opposite(s, y, correct, one)
    assert alt[0] == (s[0] ^ one)
    assert host.public(alt) == y
    assert host.data(alt) == correct
    assert qvalue(host.q, correct) == target
    assert all(alt[t(j)] ^ s[t(j)] == one for j in range(1, host.L+1))
    assert host.target(alt, one) == qvalue(host.q, host.data(s))
    assert host.assemble_opposite(alt, y, host.data(s), one) == s
    # Retaining all other coordinates and the new target determines the source.
    assert host.plant(s, host.target(raw, one), one) == raw


def check_three_bit_permutations(rng):
    # Lanes represent all triples (source data x, target y, source pin).
    lanes = 128
    one = (1 << lanes)-1
    columns = [slice_bit(i, lanes) for i in range(7)]
    data, target, pin = columns[:3], columns[3:6], columns[6]
    counter, samples, max_degree = 0, 0, 0
    for tail in permutations(range(1, 8)):
        p = (0,) + tail
        q = anf(p, 3)
        table = inverse_table(q)
        assert all(table[p[x]] == x for x in range(8))
        host = compile_host(q)
        max_degree = max(max_degree, check_shape(host))
        source = [rng.getrandbits(lanes) for _ in range(host.N)]
        source[0] = pin
        source[host.start:host.start+3] = data
        correct = qvalue(anf(table, 3), target)
        verify_planted(host, source, target, correct, one)
        counter += 1
        samples += lanes
    print(f"All {counter:,} zero-fixing three-bit permutations. {samples:,} switch cases.")
    print(f"Maximum input incidence among those doubled hosts = {max_degree}.")


# None of the seven input positions may repeat within a row.
# Position 0 is the pin. The image obtained from this host cannot be
# compressed to six bits by a linear map that stays injective on the image.
RECT = [(0, 1, 2, 3, 4), (3, 4, 5, 0, 1), (0, 4, 6, 1, 5),
        (0, 5, 6, 3, 4), (2, 5, 6, 1, 4), (2, 3, 6, 0, 1),
        (4, 5, 6, 1, 3)]


def rect_host(k):
    L = 7+5*k
    start = 6+2*L
    n = start+6*k
    rows = CORE.copy()
    for i in range(1, L+1):
        rows.append((t(1), 1, 2, 3, 4) if i == 1 else edge(i-1, i))
        rows.append(edge(i, i-1))
    for j in range(k):
        positions = [t(j+1)] + list(range(start+6*j, start+6*j+6))
        rows.extend(tuple(positions[p] for p in row) for row in RECT)
    assert len(rows) == n-1+k
    for offset in (2, 3, 4):
        for i in range(1, L+1):
            rows.append(edge(i, 1+(i-1+offset) % L))
    assert len(rows) == 2*n
    assert len({frozenset(r) for r in rows}) == len(rows)
    degrees = Counter(j for row in rows for j in row)
    assert set(degrees) == set(range(n)) and max(degrees.values()) <= 15
    return n, rows


def check_rectangular():
    assert all(len(set(r)) == 5 for r in RECT)
    assert len({frozenset(r) for r in RECT}) == 7
    tables = [{}, {}]
    for v in range(128):
        s = unpack(v, 7)
        y = pack(p5(r, s) for r in RECT)
        assert y not in tables[s[0]]
        tables[s[0]][y] = v
    assert tables[0].keys() == tables[1].keys()
    C = set(tables[0])
    diff = Counter(u ^ v for u in C for v in C)
    assert len(C) == 64 and len(diff) == 128
    print("Seven-position example. 64 common outputs, all 128 differences.")
    print("Ordered-pair multiplicities for nonzero differences:",
          sorted(Counter(diff[v] for v in range(1, 128)).items()))
    # Verify a family of actual schedules of rows, including the 2n extension.
    for k in range(1, 129):
        rect_host(k)
    print("Rectangular extension. Simple doubled hosts for k = 1..128.")


def exhaustive_smallest():
    # For q(x)=x, the free dimension is 25 and the full host has 52 rows.
    # Enumerate every base word, not just a sample of the controls.
    host = compile_host((((0,),),))
    check_shape(host)
    assert host.N == 26 and len(host.rows) == 52
    chunk = 1 << 19
    one = (1 << chunk)-1
    low = [slice_bit(i, chunk) for i in range(19)]
    histogram = []
    for high in range(64):
        base = low + [one if bit else 0 for bit in unpack(high, 6)]
        outputs = []
        for pin in (0, one):
            # For this one-bit permutation, the sum of the two path outputs
            # minus their known offset is exactly the missing data bit.
            blank = [pin ^ one]
            control = host.assemble_opposite(blank, base, [0], one)
            control[host.start+1] = 0
            x = xor(base[j] ^ p5(host.rows[j], control) for j in host.paths[0])
            sol = host.assemble_opposite(blank, base, [x], one)
            y = host.public(sol)
            assert sol[0] == pin and y[:host.N-1] == base
            outputs.append(y)
            if pin == 0:
                target = host.target(sol, one)[0]
                histogram.append(target.bit_count())
            else:
                assert sol[host.start] == target
        assert outputs[0] == outputs[1]
    assert sum(histogram) == 1 << 24
    print("Identity in dimension 1. All 33,554,432 base words and 67,108,864 pinned openings.")
    print("The 52-row outputs match. Each target bit occurs 16,777,216 times at pin zero.")


def check_nonlinear_examples(rng):
    # Odd cyclic chi maps, used here only as bijective test polynomials.
    for d in (3, 5, 7, 9):
        q = tuple(((i,), ((i+2) % d,), tuple(sorted(((i+1) % d, (i+2) % d))))
                  for i in range(d))
        table = inverse_table(q)
        for doubled in (False, True):
            host = compile_host(q, doubled)
            check_shape(host)
            for _ in range(100):
                source = [rng.getrandbits(1) for _ in range(host.N)]
                target = rng.randrange(1 << d)
                verify_planted(host, source, unpack(target, d), unpack(table[target], d), 1)
    print("Cyclic nonlinear examples. 800 sampled switches in dimensions 3, 5, 7 and 9.")


def check_circuit_family(rng):
    # Verify directly on short circuits that the designated switch bit agrees
    # with evaluating the circuit. Inputs and internal wires have fan-out <=2.
    for _ in range(100):
        d = 48
        available = [0, 0, 1, 1, 2, 2, 3, 3]
        q = [((j,),) for j in range(4)]
        program = []
        for j in range(4, d):
            a = rng.choice(available)
            if not any(x != a for x in available):
                a = available[0]
                available.remove(a)
                q.append(((j,), (a,)))
                program.append((a,))
            else:
                b = rng.choice([x for x in available if x != a])
                available.remove(a)
                available.remove(b)
                a, b = sorted((a, b))
                q.append(((j,), (a, b)))
                program.append((a, b))
            available.extend([j, j])
        # Each internal gate is a NAND or a NOT. Its constant term becomes
        # a target bit of one because the compiler strips constants.
        host = compile_host(q)
        check_shape(host)
        bits = [rng.getrandbits(1) for _ in range(4)]
        target = bits + [1]*(d-4)
        wires = bits.copy()
        for gate in program:
            wires.append(1 ^ term_value(gate, wires))
        source = [0]*host.N
        verify_planted(host, source, target, wires, 1)
    print("Circuit evaluation. 100 sampled fan-out-two circuits on 48 wires.")


def add_vector(pivots, x, coeff=0):
    """Sparse binary echelon form with a record of the basis coordinates."""
    while x:
        i = x.bit_length()-1
        if i not in pivots:
            pivots[i] = (x, coeff)
            return True
        y, c = pivots[i]
        x, coeff = x ^ y, coeff ^ c
    return False


def represent(pivots, x):
    coeff = 0
    while x:
        i = x.bit_length()-1
        if i not in pivots:
            return None
        y, c = pivots[i]
        x, coeff = x ^ y, coeff ^ c
    return coeff


def setbits(n):
    while n:
        bit = n & -n
        yield bit.bit_length()-1
        n ^= bit


def independent_reps(generators):
    """One independent generator for each variable, by shortest exchanges."""
    reps = []
    for root in range(len(generators)):
        pivots = {}
        for j, v in enumerate(reps):
            assert add_vector(pivots, v, 1 << j)
        queue, parent = [root], {root: None}
        last = None
        for i in queue:
            for v in generators[i]:
                c = represent(pivots, v)
                if c is None:
                    last = (i, v)
                    break
                for j in setbits(c):
                    if j not in parent:
                        parent[j] = (i, v)
                        queue.append(j)
            if last is not None:
                break
        if last is None:
            raise ValueError("An independent transversal does not exist.")
        reps.append(None)
        while last is not None:
            i, v = last
            reps[i] = v
            last = parent[i]
    return reps


def coordinate_blocks(generators):
    """Return the residual variables, then the square components in solving order.

    Each list generators[j] spans the possible output differences when bit j changes.
    An extra vertex with index n stands for coordinates outside the selected span.
    """
    n = len(generators)
    reps = independent_reps(generators)
    pivots = {}
    for j, v in enumerate(reps):
        assert add_vector(pivots, v, 1 << j)
    reach = [1 << j for j in range(n)]
    for j, vs in enumerate(generators):
        for v in vs:
            c = represent(pivots, v)
            reach[j] |= (1 << n) if c is None else c
    for j in range(n):
        for i in range(n):
            if (reach[i] >> j) & 1:
                reach[i] |= reach[j]
    residual = [i for i in range(n) if (reach[i] >> n) & 1]
    rest = ((1 << n)-1) ^ sum(1 << i for i in residual)
    blocks = []
    while rest:
        # A first component has no ancestor outside itself among remaining vertices.
        i = max(setbits(rest), key=lambda v: (reach[v] & rest).bit_count())
        block = [j for j in setbits(reach[i] & rest) if (reach[j] >> i) & 1]
        assert all(not ((reach[j] >> i) & 1) for j in setbits(rest) if j not in block)
        blocks.append(block)
        rest ^= sum(1 << j for j in block)
    return residual, blocks


def generators_p5(rows, n, z):
    # The variable at raw position j>0 has index j-1 in the analysis below.
    linear, quadratic = [0]*n, {}
    for i, (a, b, c, u, v) in enumerate(rows):
        for j in (a, b, c):
            if j:
                linear[j] ^= 1 << i
        if not u or not v:
            if z:
                linear[u+v] ^= 1 << i
        else:
            pair = tuple(sorted((u, v)))
            quadratic[pair] = quadratic.get(pair, 0) ^ (1 << i)
    vecs = [[v] for v in linear]
    for (a, b), v in quadratic.items():
        vecs[a].append(v)
        vecs[b].append(v)
    return vecs[1:]


def subspace_bases(n):
    """One binary reduced row-echelon basis per linear subspace."""
    for pivots in range(1, (1 << n)-1):
        ids = list(setbits(pivots))
        free = [(i, j) for i, pivot in enumerate(ids)
                for j in range(pivot+1, n) if not ((pivots >> j) & 1)]
        for mask in range(1 << len(free)):
            rows = [1 << i for i in ids]
            for k in setbits(mask):
                i, j = free[k]
                rows[i] |= 1 << j
            yield rows


def check_subspaces():
    counts = []
    for n in (3, 5, 7):
        def rotate(x, k):
            return (x >> k) | ((x & ((1 << k)-1)) << (n-k))
        count = 0
        # Polar vectors B(v,e_j) for the cyclic quadratic permutation.
        B = {v: [(rotate(v, 1) & rotate(1 << j, 2)) ^
                 (rotate(v, 2) & rotate(1 << j, 1)) for j in range(n)]
             for v in range(1, 1 << n)}
        for U in subspace_bases(n):
            span = {}
            for v in U:
                for w0 in B[v]:
                    add_vector(span, w0)
            assert len(span) > len(U)
            count += 1
        counts.append(count)
    assert counts == [14, 372, 29210]
    print(f"Cyclic polar span. All {sum(counts):,} nonzero proper subspaces in dimensions 3, 5, 7.")


def check_coordinate_blocks():
    for z in range(2):
        residual, blocks = coordinate_blocks(generators_p5(RECT, 7, z))
        assert residual and sum(map(len, blocks))+len(residual) == 6
        for n in (3, 5, 7, 9, 15):
            q = tuple(((i,), ((i+2) % n,), tuple(sorted(((i+1) % n, (i+2) % n))))
                      for i in range(n))
            for doubled in (False, True):
                host = compile_host(q, doubled)
                assert host.N == 24*n+6
                residual, blocks = coordinate_blocks(generators_p5(host.rows, host.N, z))
                data = set(range(host.start-1, host.start+n-1))
                assert not residual and any(data <= set(block) for block in blocks)
                assert sum(map(len, blocks)) == host.N-1
    print("Coordinate decomposition. Cyclic data stay together in 20 compiled instances.")
    print("The 7-position host leaves a nonempty rectangular part at either pin.")
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by omitting -O.")
    rng = Random(850214)
    check_rectangular()
    check_three_bit_permutations(rng)
    exhaustive_smallest()
    check_nonlinear_examples(rng)
    check_circuit_family(rng)
    check_subspaces()
    check_coordinate_blocks()
    print("All finite checks passed. They do not prove computational hardness.")
