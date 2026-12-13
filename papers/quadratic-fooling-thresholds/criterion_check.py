"""Finite checks for the incidence criterion, triangles and disjoint products.

All tables are bit masks. The small incidence counts use exact lists built by
degree filtering. Derivative reconstruction is checked separately.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def bits(positions):
    return sum(1 << i for i in positions)


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def span_with_solutions(columns):
    span = {0: 0}
    for i, column in enumerate(columns):
        if column in span:
            return None
        span.update({x ^ column: z | (1 << i) for x, z in span.items()})
    return span


def polar_rank(z, t):
    matrix = [0] * t
    for bit, (i, j) in enumerate(combinations(range(t), 2), t):
        if z >> bit & 1:
            matrix[i] |= 1 << j
            matrix[j] |= 1 << i
    return rank(matrix)


def inputs(n):
    return [bits(x for x in range(1 << n) if (x >> i) & 1) for i in range(n)]


def all_columns(single):
    return single + [x & y for x, y in combinations(single, 2)]


def catalogue(n, k, q):
    # Truth tables with value zero at the origin represent coefficients
    # modulo the constant. Enumerate the degree-filtered space directly.
    variables = inputs(n)
    columns = []
    for degree in range(1, min(n, k) + 1):
        for indices in combinations(range(n), degree):
            word = (1 << (1 << n)) - 1
            for i in indices:
                word &= variables[i]
            columns.append(word)
    size = 1 << n
    return {f for f in span_with_solutions(columns)
            if f and q * abs(size - 2 * f.bit_count()) >= size}


def mark(single, n, j, linear_list, product_list):
    mask = (1 << (1 << n)) - 1
    columns = [w ^ (mask if w & 1 else 0) for w in all_columns(single)]
    solutions = span_with_solutions(columns)
    if solutions is None:
        return 1
    t = len(single)
    if any(w in linear_list and z < 1 << t for w, z in solutions.items()):
        return 2
    threshold = 2 * (2*j - 1).bit_length()
    if any(w in product_list and polar_rank(z, t) >= threshold
           for w, z in solutions.items()):
        return 3
    return 0


def max_gap_numerator(single, n):
    # Direct Gray-code traversal of every test, independent of the rank rule.
    t = len(single)
    image, uniform = all_columns(single), all_columns(inputs(t))
    x = y = best = 0
    for i in range(1, 1 << len(image)):
        bit = (i & -i).bit_length() - 1
        x ^= image[bit]
        y ^= uniform[bit]
        best = max(best, abs((x.bit_count() << t) - (y.bit_count() << n)))
    return best  # common denominator 2**(n+t)


def small_profile(single, n, q, test_data):
    # Return the two contributions from the approximation at a common
    # denominator 2**(n+t). For this check we enumerate the small span
    # and filter by bias. The sparse search in each fibre is tested separately.
    t = len(single)
    threshold = 2 * (2*q - 1).bit_length()
    columns = all_columns(single)
    low = high = 0
    values = [0]
    for col in columns:
        values += [word ^ col for word in values]
    for value, (r, uniform_ones) in zip(values, test_data, strict=True):
        ones = value.bit_count()
        if r < threshold:
            low = max(low, abs((ones << t) - (uniform_ones << n)))
        else:
            bias = abs((1 << n) - 2*ones)
            if q*bias >= 1 << n:
                high = max(high, bias << (t-1))
    return low, high


def formal_tests(t):
    # List in coefficient order. The direct optimiser uses a Gray walk.
    tables = [0]
    for col in all_columns(inputs(t)):
        tables += [word ^ col for word in tables]
    return [(polar_rank(i, t), w.bit_count()) for i, w in enumerate(tables)]


def incidence_counts():
    n, j = 4, 2
    x = inputs(n)
    linear_list = catalogue(n, 2, j*j)
    product_list = catalogue(n, 4, j)
    rows = [x[a] ^ (x[b] & x[c]) for a, b, c in permutations(range(n), 3)]
    unmarked = []
    discrepancies = high_wins = worst = 0
    for t in range(1, 5):
        good = 0
        data = formal_tests(t)
        for indices in combinations(range(len(rows)), t):
            values = [rows[i] for i in indices]
            flag = mark(values, n, j, linear_list, product_list)
            gap = max_gap_numerator(values, n)
            denom = 1 << (n+t)
            low, high = small_profile(values, n, j, data)
            error = abs(max(low, high) - gap)
            require(4*j*error <= 3*denom)
            high_wins += high > low
            discrepancies += error != 0
            worst = max(worst, error << (4-t))
            if flag:
                require(2*j*j*gap >= denom)
            else:
                good += 1
                require(j*gap <= 2*denom)
                require(gap == 0)  # special to these parameters
        unmarked.append(good)
        if t <= 3:
            ordered_good = sum(mark(list(v), n, j, linear_list, product_list) == 0
                               for v in product(rows, repeat=t))
            require(ordered_good == factorial(t) * good)
    require(unmarked == [24, 120, 0, 0])
    require((high_wins, discrepancies, worst) == (5616, 5616, 32))
    print(f"XOR-AND, n = 4, j = 2: {sum(comb(24, i) for i in range(1,5))} subsets.")
    print(f"  Unmarked at lengths 1 to 4: {unmarked}. Ordered counts checked up to 3.")
    print(f"Additive estimate: {high_wins} strict high-rank wins, "
          f"{discrepancies} discrepancies, worst error {worst}/256.")


def rank_four_example():
    # One six-input predicate, applied with four cyclic permutations.
    def rotate(z):
        return ((z << 1) | (z >> 3)) & 15

    def quadratic(z):
        return (z & (z >> 2) & 1) ^ ((z >> 1) & (z >> 3) & 1)

    def word(z, mode):
        if mode < 2 or not quadratic(z):
            return z
        if z.bit_count() == 2:
            return 0 if mode == 2 else 15
        return 15 ^ z if mode == 2 else (15 ^ z) | rotate(15 ^ z)

    values = []
    for seed in range(64):
        z, mode = seed & 15, seed >> 4
        require(word(rotate(z), mode) == rotate(word(z, mode)))
        values.append(word(z, mode))
    single = [bits(i for i, z in enumerate(values) if z >> a & 1) for a in range(4)]
    require(len(set(values)) == 16)
    masks = list(span_with_solutions(single))
    largest = max(abs(64 - 2*f.bit_count()) for f in masks if f)
    test = single[0] & single[2] ^ single[1] & single[3]
    require(largest == 8 and 64 - 2*test.bit_count() == 40)
    require(polar_rank((1 << 5) | (1 << 8), 4) == 4)
    # The parity bound excludes (ii). The displayed witness suffices for (iii).
    require(mark(single, 6, 2, set(), {test}) == 3)
    low, high = small_profile(single, 6, 2, formal_tests(4))
    exact = max_gap_numerator(single, 6)
    require((low, high, exact) == (112, 320, 192))
    require(8 * abs(high-exact) <= 3 * 1024)
    print("Cyclic example: full support, parity bias 8/64, rank-four bias 40/64.")
    print(f"  Exact gap {exact}/1024, low-rank gap {low}/1024, "
          f"high-rank estimate {high}/1024.")


def decoder():
    # Shifts of a degree-two polynomial. All tuples of three directions
    # are included, even dependent ones. Count every one-error location.
    def f(x):
        return (x & 1) & ((x >> 1) & 1)

    size = 32
    for x in range(size):
        votes = sum((-1)**(f(x ^ h) ^ f(x)) for h in range(size))
        require(votes == 16 * (-1)**f(x))
    errors = Counter()
    for a, b, c in product(range(size), repeat=3):
        shifts = [a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c]
        require(sum(f(u) for u in shifts) % 2 == f(0))
        errors.update(k for k, v in Counter(shifts).items() if v % 2)
    require(2 * max(errors.values()) < size**3)
    print(f"Cube correction: {size**3} direction tuples, worst single-error count "
          f"{max(errors.values())}.")


def binary_spaces(n):
    """List each subspace by its unique reduced row echelon basis."""
    for dim in range(n + 1):
        for pivots in combinations(range(n), dim):
            choices = [(i, j) for j in range(n) if j not in pivots
                       for i, pivot in enumerate(pivots) if pivot < j]
            for flags in product((0, 1), repeat=len(choices)):
                rows = [1 << p for p in pivots]
                for (i, j), flag in zip(choices, flags):
                    if flag:
                        rows[i] |= 1 << j
                yield rows


def rank_queries():
    # The rank-four minor query on all affine spaces of alternating 4x4 matrices.
    ranks = [polar_rank(z << 4, 4) for z in range(64)]
    count = positive = 0
    for basis in binary_spaces(6):
        span = span_with_solutions(basis)
        short = [v for v, z in span.items() if z.bit_count() <= 4]
        for translate in range(64):
            direct = any(ranks[translate ^ v] == 4 for v in span)
            require(direct == any(ranks[translate ^ v] == 4 for v in short))
            positive += direct
            count += 1
    require(count == 2825 * 64 and positive == 174644)
    print(f"Rank queries: {count} subspace and offset pairs, {positive} positive.")


def triangle_pairs():
    # Every private edge of either triangle must touch every opposite one
    # or have an adjacency to it. Enumerate all possible cross graphs.
    checked = passed = 0
    for overlap in (0, 1):
        a = {0, 1, 2}
        b = {3, 4, 0 if overlap else 5}
        left, right = list(combinations(a, 2)), list(combinations(b, 2))
        options = list(product(a-b, b-a))
        for mask in range(1 << len(options)):
            cross = {e for i, e in enumerate(options) if mask >> i & 1}
            graph = set(left + right) | cross
            graph |= {(y, x) for x, y in graph}
            checked += 1
            if all(set(u).intersection(v) or any(t in graph for t in product(u, v))
                   for u, v in product(left, right)):
                require(len(cross) >= (1 if overlap else 3))
                passed += 1
    require((checked, passed) == (528, 349))
    print(f"Triangle pairs: {checked} cross graphs, {passed} without a separated pair.")


def triangles():
    triples = [set(t) for t in combinations(range(6), 3)]
    edges = [set(combinations(sorted(t), 2)) for t in triples]
    count = 0
    for size in range(1, 5):
        for ids in combinations(range(len(triples)), size):
            multiplicity = Counter(e for i in ids for e in edges[i])
            if not all(any(multiplicity[e] == 1 for e in edges[i]) for i in ids):
                continue
            for mask in range(64):
                pinned = {v for v in range(6) if mask >> v & 1}
                if any(c % 2 and not pinned.intersection(e)
                       for e, c in multiplicity.items()):
                    continue
                count += 1
                for i in ids:
                    hit = triples[i] & pinned
                    require(len(hit) >= 2 or
                            (len(hit) == 1 and
                             multiplicity[tuple(sorted(triples[i] - hit))] >= 2))
    require(count == 101150)
    print(f"Triangles: {count} restrictions with private edges and zero quadratic part.")


def deletion():
    # Check injectivity of (g, delta) -> private quartics of f*g + delta*gamma(f).
    # Two extra variables suffice to represent any outside pair in g.
    cases = 0
    for states in product(range(3), repeat=8):  # private, shared, pinned
        if sum(states) > 4:
            continue
        private = bits(i for i, s in enumerate(states) if s == 0)
        edges = [3 << i for i in range(0, 8, 2) if 2 not in states[i:i+2]]
        free = [i for i, s in enumerate(states) if s == 1] + [8, 9]
        columns = []
        for u, v in combinations(free, 2):
            pair = (1 << u) | (1 << v)
            column = 0
            for e in edges:
                if not (e & pair) and e & private:
                    column ^= 1 << (pair | e)
            columns.append(column)
        columns.append(bits(a | b for a, b in combinations(edges, 2)
                            if (a | b) & private))
        require(rank(columns) == len(columns))
        cases += 1
    require(cases == 423)
    print(f"Matching deletion: {cases} admissible slot patterns on four products.")


def following_entry():
    # On a four-set, one orientation of each partition starts with a new end.
    # The first orientation receives a 1 from the last row, the other two a 0.
    # Enumerate all incidence tables and all contributions on their supports.
    cases = 0
    for membership in product(range(16), repeat=3):
        for contributions in product(*[[i for i in range(16) if i & ~m == 0]
                                      for m in membership]):
            entries = [c.bit_count() % 2 for c in contributions]
            entries[0] ^= 1
            if sum(entries) % 2:
                continue
            eligible = (0,) if entries[0] == 0 else (1, 2)
            require(any(contributions[i] for i in eligible))
            cases += 1
    require(cases == 265720)
    print(f"Following a nonzero entry: {cases} admissible incidence and response patterns.")


if __name__ == "__main__":
    incidence_counts()
    rank_four_example()
    decoder()
    rank_queries()
    triangle_pairs()
    triangles()
    deletion()
    following_entry()
