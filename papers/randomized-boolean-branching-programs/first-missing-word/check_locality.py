"""Finite checks for Finding any missing word of the walk decoder.

Use Python 3.10+ with assertions. Small models test the separate arguments.
Their instruction lengths do not instantiate the asymptotic bit budgets.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from check_prefix import move


def check_degree():
    # Compute every algebraic normal form of a nonzero four-bit function.
    # A rare index-validity predicate in the paper is one such function.
    for table in range(1, 1 << 16):
        coeff = [(table >> x) & 1 for x in range(16)]
        for bit in (1, 2, 4, 8):
            for x in range(16):
                if x & bit:
                    coeff[x] ^= coeff[x ^ bit]
        degree = max(x.bit_count() for x, c in enumerate(coeff) if c)
        assert table.bit_count() * 2**degree >= 16
    print("Nonzero Boolean functions checked by degree: 65535")


def check_names():
    cases = 0
    for n in range(1, 16):
        for k in range(1, n+1):
            u = (n//k).bit_length() - 1
            buckets = (n + 2**u - 1) >> u
            assert buckets <= 2*k
            for face in combinations(range(n), k):
                low = [x % 2**u for x in face]
                counts = Counter(x >> u for x in face)
                runs = "".join("1"*counts[i]+"0" for i in range(buckets))
                assert u*k + len(runs) <= k*(u+3)
                # Number of preceding zeros at the j-th one.
                high = [i-j for j, i in enumerate(i for i, c in enumerate(runs) if c == "1")]
                assert tuple((h << u) + l for h, l in zip(high, low)) == face
                cases += 1
    print(f"Free-set names decoded: {cases}")


def check_expansion():
    # The paper uses a conservative walk power. Verify (4) directly on
    # every subset of a 4 x 4 torus for a short power and small demands.
    side = 4
    m = side**2
    neighbors = [{i} for i in range(m)]
    steps = 0
    while F(471, 500)**(2*steps) > F(1, 8):
        neighbors = [{move(v, label, side) for v in ns for label in range(16)}
                     for ns in neighbors]
        steps += 1
    for mask in range(1, 2**m):
        near = set().union(*(neighbors[i] for i in range(m) if mask >> i & 1))
        assert len(near) >= min(2*mask.bit_count(), 3*m//4)
    print(f"Powered graph neighborhoods: {2**m-1}, walk length {steps}")


# A second wiring graph with four bins, each of capacity two. Omit
# the diagonal. The contraction is 1/3 and sigma is 1/4.
NEAR = [[i for i in range(4) if i != j] for j in range(4)]


def route(lengths):
    """Match individual requested bits, then pack each allocation contiguously."""
    owner = {}

    def augment(left, seen):
        j, _ = left
        for i in NEAR[j]:
            for slot in ((i, 0), (i, 1)):
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in owner or augment(owner[slot], seen):
                    owner[slot] = left
                    return True
        return False

    for j, length in enumerate(lengths):
        for bit in range(length):
            assert augment((j, bit), set())
    amounts = Counter((j, i) for (i, _), (j, _) in owner.items())
    used = [0]*4
    plan = []
    for j, length in enumerate(lengths):
        row = []
        for i in NEAR[j]:
            size = amounts[j, i]
            row.append((i, used[i], size))
            used[i] += size
        assert sum(size for _, _, size in row) == length
        plan.append(row)
    assert max(used) <= 2
    return plan


def pack(indices, plan):
    bins = [[None]*2 for _ in range(4)]
    for bits, row in zip(indices, plan):
        cursor = 0
        for i, start, size in row:
            for j in range(start, start+size):
                assert bins[i][j] is None
                bins[i][j] = bits[cursor]
                cursor += 1
        assert cursor == len(bits)
    return [tuple(0 if x is None else x for x in buf) for buf in bins]


def read(row, bins):
    return tuple(x for i, start, size in row for x in bins[i][start:start+size])


def check_profiles():
    profiles = words = 0
    for lengths in product(range(4), repeat=4):
        if sum(lengths) > 6:
            continue
        plan = route(lengths)
        profiles += 1
        for indices in product(*(product((0, 1), repeat=b) for b in lengths)):
            bins = pack(indices, plan)
            assert all(read(row, bins) == bits for row, bits in zip(plan, indices))
            words += 1
    print(f"Demand profiles: {profiles}, index tuples recovered: {words}")


def follow(test, block, state, bits):
    vertex, hits = state
    for bit in bits:
        if block == 3:
            continue  # Unused suffix past the deadline.
        vertex ^= bit
        hits = min(8, hits + (vertex == ((test >> block) & 1)))
    return vertex, hits


def check_layered_programs():
    # A test names the three desired states on consecutive triples.
    # Last triple past the deadline needs all three bits in two-bit bins.
    triples = list(product((0, 1), repeat=3))
    flags = 0
    union = set()
    for test in range(8):
        flagged = set()
        for word in product(triples, repeat=4):
            path = [(0, 0)]
            for j, bits in enumerate(word):
                path.append(follow(test, j, path[-1], bits))
            if path[-1][1] < 8:
                continue
            flagged.add(word)
            flags += 1
            choices = [[bits for bits in triples
                        if follow(test, j, path[j], bits) == path[j+1]] for j in range(4)]
            lengths = [(len(row)-1).bit_length() for row in choices]
            assert sum(lengths) <= 6 and lengths[3] == 3
            # All recombinations keep the same accepting boundaries.
            for recombined in product(*choices):
                state = (0, 0)
                for j, bits in enumerate(recombined):
                    state = follow(test, j, state, bits)
                assert state == path[-1]
            indices = []
            for j, row in enumerate(choices):
                index = row.index(word[j])
                indices.append(tuple(index >> i & 1 for i in range(lengths[j])))
            plan = route(lengths)
            bins = pack(indices, plan)
            decoded = []
            for j in range(4):
                # Decode without reading the omitted bin, any other
                # instructions, or any intermediate state of another block.
                local = list(bins)
                local[j] = None
                index = sum(bit << i for i, bit in enumerate(read(plan[j], local)))
                candidates = [bits for bits in triples
                              if follow(test, j, path[j], bits) == path[j+1]]
                decoded.append(candidates[index])
            assert tuple(decoded) == word
        assert len(flagged) == 80
        union.update(flagged)
    assert len(union) < 2**12
    print(f"Flagged test-word pairs recovered locally: {flags}")
    print(f"Distinct flagged words across eight names: {len(union)}")


if __name__ == "__main__":
    check_degree()
    check_names()
    check_expansion()
    check_profiles()
    check_layered_programs()
