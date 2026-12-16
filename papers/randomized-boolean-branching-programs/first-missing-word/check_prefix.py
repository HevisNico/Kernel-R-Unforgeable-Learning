"""Exact finite checks for Short certificates for the first nonzero bit.

Requires Python 3.10+ and assertions. No third-party dependencies.
Small models exercise the arguments without instantiating K's large constants.
"""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import ceil, comb

if not __debug__:
    raise RuntimeError("Enable assertions for these checks.")


def hit(mask, v):
    return (mask >> v) & 1


def load_bound(entries, alphabet, s, ends):
    """Minimum aggregate cost for s origins and unconstrained other records."""
    value, previous = s * len(entries), s
    for end in ends:
        counts = [sum(hit(mask, v) for deadline, mask in entries if deadline >= end)
                  for v in range(alphabet)]
        value += (end - previous) * min(counts)
        previous = end
    return value


def cost(test, word):
    deadline, mask = test
    return sum(hit(mask, v) for v in word[:deadline])


def check_lists():
    # Compare (2) to all strings, independently of any graph.
    ends = (2, 4)
    universe = tuple(product(ends, (1, 3, 5)))
    words = list(product(range(3), repeat=ends[-1]))
    costs = {f: [cost(f, w) for w in words] for f in universe}
    lists = cuts = 0
    for size in range(1, 6):
        for entries in combinations_with_replacement(universe, size):
            deadline_sum = sum(end for end, _ in entries)
            last = -1
            for s in range(ends[0]+1):
                indices = [i for i, w in enumerate(words) if w[:s] == (0,)*s]
                lower = load_bound(entries, 3, s, ends)
                assert last <= lower
                last = lower
                assert lower == min(sum(costs[f][i] for f in entries) for i in indices)
                for eta in (F(1, 4), F(13, 32), F(1, 2), F(3, 4)):
                    if lower >= eta * deadline_sum:
                        caps = {f: eta * f[0] for f in entries}
                        assert not any(all(costs[f][i] < caps[f] for f in entries)
                                       for i in indices)
                        cuts += 1
            lists += 1
    print(f"Load verifier: {lists:,} multisets, {cuts:,} certified cuts checked by enumeration.")


def plan_cost(f, weights, s, ends):
    deadline, mask = f
    total, previous = F(s), s
    for end, row in zip(ends, weights):
        if end > deadline:
            break
        bad = sum(w for v, w in enumerate(row) if hit(mask, v))
        total += (end-previous)*F(bad, sum(row))
        previous = end
    return total


def choose_plan(faces, s, ends, alphabet, eta, xi):
    """Run page 5, stopping early if the accumulated list already verifies."""
    beta = xi*ends[0] / (4*ends[-1])
    rounds = ceil(F((alphabet-1).bit_length(), 1) / beta**2)
    weights = [[1]*alphabet for _ in ends]
    entries = []
    loads = [[0]*alphabet for _ in ends]
    budget = 0
    for _ in range(rounds):
        violations = [f for f in faces if plan_cost(f, weights, s, ends) > (eta+xi)*f[0]]
        if not violations:
            return weights, entries
        deadline, mask = violations[0]
        entries.append(violations[0])
        budget += deadline
        current, previous = s*len(entries), s
        for end, row, counts in zip(ends, weights, loads):
            if end <= deadline:
                for v in range(alphabet):
                    counts[v] += hit(mask, v)
                    row[v] *= beta.denominator - beta.numerator * hit(mask, v)
            current += (end-previous)*min(counts)
            previous = end
        if current >= eta*budget:
            return None, entries
    raise AssertionError("The regret bound would force a certificate by the last update.")


def check_plans():
    first, second = (8, 3), (16, 5)
    ends, eta = (8, 16), F(13, 32)
    assert load_bound([first, second], 3, 2, ends) == 10 > eta*24
    assert all(load_bound([f], 3, 2, ends) < eta*f[0] for f in (first, second))
    word = [0, 1, 1] + [2]*5 + [1]*8
    assert all(cost(f, word) < eta*f[0] for f in (first, second))

    # Use a coarser xi for a small stress test of the actual update loop.
    families = [subset for count in range(1, 4)
                for subset in combinations([1, 3, 5], count)]
    plans = rejected = longest = 0
    xi = F(1, 16)
    for left, right in product(families, repeat=2):
        faces = [(8, mask) for mask in left] + [(16, mask) for mask in right]
        for s in range(5):
            weights, entries = choose_plan(faces, s, ends, 3, eta, xi)
            longest = max(longest, len(entries))
            if weights is None:
                assert load_bound(entries, 3, s, ends) >= eta * sum(d for d, _ in entries)
                rejected += 1
            else:
                assert all(plan_cost(f, weights, s, ends) <= (eta+xi)*f[0] for f in faces)
                plans += 1
    assert plans and rejected and longest > 1
    print(f"Face updates: {plans} plans, {rejected} obstructions, longest list {longest:,}.")


def check_schedule():
    # Exact power comparisons and the two extreme hit allocations from (4).
    deadlines = 0
    for d, g in product((4, 7, 9, 20, 40), (1, 7, 59, 127)):
        eta = F(2, 2**d)
        q = eta / 2**(g+2)
        for last in (d, d+1, 2*d-1, 3*d+2):
            rates = [F(1, 2**(g*((last-i)//d))) for i in range(last+1)]
            xi = eta*rates[0] / 2**(g+4)
            assert all(x == 1 for x in rates[-d:])
            assert eta/2 + q + xi < 3*eta/4
            for j, r in enumerate(rates):
                c = r / 2**g
                assert all(c <= x <= r for x in rates[max(0, j-d):j+1])
                assert 16*xi <= c*eta and q*r <= c*eta/4
                for h in (0, eta/2, eta+xi):
                    assert h - c*max(h-eta/2, 0) + q*r + xi < eta
                # Fill the cheapest positions first to maximize retained hits.
                remaining, kept = (eta+xi)*2**j, F(0)
                for i in range(j+1):
                    mass = min(remaining, 1 if i == 0 else 2**(i-1))
                    kept += mass*(1-rates[i])
                    remaining -= mass
                assert remaining == 0 and kept/2**j + q*r + xi < eta
                deadlines += 1
    print(f"Replacement rates: {deadlines:,} dyadic deadlines including g = 59.")

def move(vertex, label, side):
    x, y = divmod(vertex, side)
    if label < 8:
        sign = -1 if label & 4 else 1
        if label & 2:
            y = (y + sign*(2*x + (label & 1))) % side
        else:
            x = (x + sign*(2*y + (label & 1))) % side
    return side*x+y


def route(start, target, side):
    # Each pair of shears adds one to a coordinate. Pad with holding moves.
    x, y = divmod(start, side)
    a, b = divmod(target, side)
    labels = [4, 1]*((a-x) % side) + [6, 3]*((b-y) % side)
    assert len(labels) <= 16
    return labels + [8]*(16-len(labels))


def check_rounding():
    # Keep one record for travel even though the path reaches its target
    # at that record. Compare costs to the unrounded law at each deadline.
    cases = updates = 0
    for side, seed in product((2, 4), range(8)):
        alphabet = side**2
        ends, size, gamma = (255, 510, 1020), 16, F(1, 8)
        faces = [(end, 1 | (1 << v)) for end in (*ends, 2040) for v in range(1, alphabet)]
        weights = [F(1)] * len(faces)
        totals = [F(0)] * len(faces)
        planned = [F(0)] * len(faces)
        charged, rounds = 0, 0
        word = []
        current = seed % alphabet
        for i, end in enumerate(ends):
            row = [1 + (seed+v*3+i*7) % 11 for v in range(alphabet)]
            # Dyadically increase the uniform fraction up to one.
            rate = F(1, 2**(len(ends)-1-i))
            law = [rate/alphabet + (1-rate)*w/sum(row) for w in row]
            active = [j for j, (d, _) in enumerate(faces) if d >= end]
            forms = [[hit(mask, v) for v in range(alphabet)] for _, mask in faces]
            mass = [sum(a*b for a, b in zip(law, f)) for f in forms]
            length = end - len(word)
            for j in active:
                planned[j] += length*mass[j]
            full, remainder = divmod(length, size)
            for _ in range(full):
                scores = [sum(weights[j]*(forms[j][v] - mass[j]) for j in active)
                          for v in range(alphabet)]
                target = min(range(alphabet), key=scores.__getitem__)
                assert scores[target] <= 0
                for j in active:
                    z = forms[j][target] - mass[j]
                    weights[j] *= 1 + gamma*z
                    totals[j] += z
                assert sum(weights) <= len(faces)
                for label in route(current, target, side):
                    current = move(current, label, side)
                assert current == target and move(current, 8, side) == current
                word.extend([current]*size)
                charged += 1
                rounds += 1
                updates += 1
            word.extend([current]*remainder)
            charged += remainder
            assert len(word) == end
            for j in active:
                assert gamma*totals[j] <= (len(faces)-1).bit_length() + 2*gamma**2*rounds
                assert cost(faces[j], word) <= planned[j]+size*totals[j]+charged
        cases += 1
    print(f"Rounding: {cases} walks, {updates:,} targets reached with explicit labels.")



def check_returns():
    # Build passes of a small Margulis walk starting at the origin.
    # Enumerate arbitrary three-record prefixes. Rejoin a reference walk
    # after one full interval and compare the entire vector of test costs.
    comparisons = 0
    side = 4
    vertices = side**2
    tail = []
    current = 0
    for label in (3, 0, 0, 5, 1, 2, 4, 7):
        current = move(current, label, side)
        tail.append(current)
    baseline = [0]*4 + tail
    masks = [1 | (1 << v) for v in range(1, vertices)]
    faces = [(d, mask) for d in (4, 8, 12) for mask in masks]
    bounds = [cost(f, baseline) for f in faces]
    for prefix in product(range(vertices), repeat=3):
        current = prefix[-1]
        for label in route(current, 0, side):
            current = move(current, label, side)
        assert current == 0
        changed = list(prefix) + [current] + tail
        assert all(cost(f, changed) <= original for f, original in zip(faces, bounds))
        comparisons += len(faces)
    print(f"Returns: {vertices**3:,} prefixes, {comparisons:,} comparisons after rejoining.")


def check_gap():
    # Enumerate arbitrary suffixes, including repetitions, in small alphabets.
    # A tuple may repeat vertices. Check existence at s=h-t-1 and failure
    # for every extension through the next t positions at s=h-t.
    cases = blocked = 0
    for p, h, t in ((8, 3, 1), (12, 4, 2), (16, 5, 3)):
        alphabet = t*p+2
        s = h-t-1
        assert h-1 + F((p-h+1)*t, alphabet-1) < h
        word = (0,)*s + tuple(range(1, p-s+1))
        assert len(word) == p
        for tup in product(range(alphabet), repeat=t):
            bad = {0, *tup}
            assert sum(v in bad for v in word) < h
            forced = (0,)*(s+1) + tup
            assert sum(v in bad for v in forced) == h
            blocked += 1
        cases += 1
    # Test the face capacity formula, strict inequalities and nonrepetition.
    for n, k in ((64, 8), (256, 32), (1024, 128), (4096, 512)):
        side = 1 << (2*(n-1).bit_length())
        vertices = side**2
        t = (comb(n, k).bit_length()-1) // (vertices.bit_length()-1)
        assert vertices**t <= comb(n, k) < vertices**(t+1)
        v = move(0, 3, side)
        for j in range(2*n):
            assert v == 2*j*side+1
            v = move(v, 0, side)
    print(f"Changed tests: {cases} finite gaps, {blocked:,} forced tuples, 4 labelled paths.")


if __name__ == "__main__":
    check_lists()
    check_plans()
    check_schedule()
    check_rounding()
    check_returns()
    check_gap()
    print("All prefix checks passed.")
