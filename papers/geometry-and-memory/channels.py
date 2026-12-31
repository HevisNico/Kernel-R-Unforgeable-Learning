"""Finite channel tests for the two diagnostics.

Only Python's standard library is needed. All prior and observation
probabilities are represented by integer weights with common denominators.
The scores are the Bayes probability of a correct label, before any
normalization. A triangle has oriented edges 12, 23 and 13. A star reveals
the labels of all three leaves and uses either three outgoing or three
incoming edges at its centre.

The shape test below is independent of the two inference tests. It checks
the cyclic difference formula directly under every state relabelling.
This suffices at the two prime alphabet sizes considered here.
"""
from fractions import Fraction
from itertools import permutations, product


def difference_form(channel, prior):
    """Does the entire stochastic law have the required form?"""
    q = len(prior)
    assert q in (2, 3)
    if len(set(prior)) != 1:
        return False
    for labels in permutations(range(q)):
        # Equal differences must have identical distributions. Distinct
        # differences must have disjoint sets of possible reports.
        rows = [None] * q
        for (x, z), row in zip(product(range(q), repeat=2), channel):
            d = (labels[z] - labels[x]) % q
            if rows[d] is not None and rows[d] != row:
                break
            rows[d] = row
        else:
            if all(sum(w > 0 for w in col) <= 1 for col in zip(*rows)):
                return True
    return False


def triangle_numerator(events, q):
    """For each word of reports, maximize each posterior separately."""
    posterior = {}
    for reports, x, y, z, weight in events:
        if reports not in posterior:
            posterior[reports] = ([0] * q, [0] * q, [0] * q)
        a, b, c = posterior[reports]
        a[x] += weight
        b[y] += weight
        c[z] += weight
    return sum(max(a) + max(b) + max(c) for a, b, c in posterior.values())


def pinned_triangle(events):
    """Can the source and the reports determine the sink?"""
    observed = {}
    for reports, x, _, z, weight in events:
        if weight and observed.setdefault((x, reports), z) != z:
            return False
    return True


def deterministic_scores(table, prior, triples):
    """Enumerate all triangle and genie observations of a noiseless table."""
    q = len(prior)
    tri = triangle_numerator(
        (((table[q*x+y], table[q*y+z], table[q*x+z]), x, y, z, mass)
         for x, y, z, mass in triples), q)
    out = inc = 0
    for a, b, c, mass in triples:
        # Distinct known leaf labels identify distinct observations even
        # when the three report symbols happen to coincide.
        outgoing, incoming = {}, {}
        for x, weight in enumerate(prior):
            row = q*x
            u = (table[row+a], table[row+b], table[row+c])
            v = (table[q*a+x], table[q*b+x], table[q*c+x])
            outgoing[u] = max(weight, outgoing.get(u, 0))
            incoming[v] = max(weight, incoming.get(v, 0))
        out += mass * sum(outgoing.values())
        inc += mass * sum(incoming.values())
    return tri, out, inc


def stochastic_scores(channel, prior):
    """Sum over report probabilities, including repeat and erasure symbols."""
    q = len(prior)
    d = sum(channel[0])
    assert len(channel) == q*q and min(prior) > 0 and d > 0
    assert all(len(row) == len(channel[0]) and sum(row) == d and min(row) >= 0
               for row in channel)
    alphabet = range(q)
    support = [tuple((i, w) for i, w in enumerate(row) if w)
               for row in channel]

    def outcomes(i, j, k):
        for (a, r), (b, s), (c, t) in product(support[i], support[j], support[k]):
            yield (a, b, c), r*s*t

    def triangles():
        for x, y, z in product(alphabet, repeat=3):
            mass = prior[x]*prior[y]*prior[z]
            for obs, weight in outcomes(q*x+y, q*y+z, q*x+z):
                yield obs, x, y, z, mass*weight

    def star(reverse):
        total = 0
        for i, j, k in product(alphabet, repeat=3):
            best = {}
            for x in alphabet:
                edges = ((q*i+x, q*j+x, q*k+x) if reverse
                         else (q*x+i, q*x+j, q*x+k))
                for obs, weight in outcomes(*edges):
                    best[obs] = max(best.get(obs, 0), prior[x]*weight)
            total += prior[i]*prior[j]*prior[k]*sum(best.values())
        return Fraction(total, sum(prior)**4 * d**3)

    tri = Fraction(triangle_numerator(triangles(), q), 3*sum(prior)**3 * d**3)
    assert pinned_triangle(triangles()) == (star(True) == 1)
    return tri, star(False), star(True)


def exhaustive(prior):
    m = 3
    q = len(prior)
    n = sum(prior)
    triples = [(x, y, z, prior[x]*prior[y]*prior[z])
               for x, y, z in product(range(q), repeat=3)]
    deterministic = [tuple(int(y == j) for j in range(m)) for y in range(m)]
    total = blind = stars = both = shapes = 0
    for table in product(range(m), repeat=q*q):
        tri, out, inc = deterministic_scores(table, prior, triples)
        assert 3*max(prior)*n**2 <= tri <= 3*n**3
        assert max(prior)*n**3 <= min(out, inc) <= max(out, inc) <= n**4
        triangle_ok = tri == 3*max(prior)*n**2
        stars_ok = out == inc == n**4
        channel = tuple(deterministic[y] for y in table)
        shape = difference_form(channel, prior)
        pinned = pinned_triangle(
            (((table[q*x+y], table[q*y+z], table[q*x+z]), x, y, z, mass)
             for x, y, z, mass in triples))
        assert pinned == (inc == n**4)
        assert (triangle_ok and pinned) == shape
        assert (triangle_ok and stars_ok) == shape, (prior, table, tri, out, inc)
        total += 1
        blind += triangle_ok
        stars += stars_ok
        both += triangle_ok and stars_ok
        shapes += shape
    assert total == m**(q*q) and both == shapes
    assert shapes == (6 if len(set(prior)) == 1 else 0)
    print(f'{q} {m} {str(prior):11s} {total:6} {blind:10} {stars:9} {both:6} {shapes:6}')
    return total


def example(name, prior, channel, expected):
    scores = stochastic_scores(channel, prior)
    tri, out, inc = scores
    diagnostic = tri == Fraction(max(prior), sum(prior)) and out == inc == 1
    assert diagnostic == difference_form(channel, prior)
    assert scores == expected, (name, scores)
    print(f'{name:26s}', *(str(v) for v in scores), 'pass' if diagnostic else 'fail')


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so that all tests are enabled')
    print('q m prior        tables   triangle bothStars   both  shape')
    count = sum(exhaustive(p) for p in [(1, 1), (1, 2), (1, 1, 1), (1, 2, 4)])
    print(count, 'deterministic table/prior pairs checked.')
    print('Example                    triangle outgoing incoming classification')
    # For equal bits there are two possible reports in ratio 1:2.
    # A third report is reserved for unequal bits.
    eq, alt, neq = (1, 2, 0), (2, 1, 0), (0, 0, 3)
    example('Split report, valid', (1, 1), [eq, neq, neq, eq],
            (Fraction(1, 2), 1, 1))
    # Preserve the supports but let the ratio reveal the old orientation.
    # Three equal labels give three independent hints (20/27 accuracy).
    # All other triples give one hint (2/3). The weighted mean is 37/54.
    example('Split report, biased law', (1, 1), [eq, neq, neq, alt],
            (Fraction(37, 54), 1, 1))
    # With one-third erasure probability a root is ambiguous to the
    # genie precisely when all three reports are erased.
    row0, row1 = (2, 0, 1), (0, 2, 1)
    example('Random erasure', (1, 1), [row0, row1, row1, row0],
            (Fraction(1, 2), Fraction(53, 54), Fraction(53, 54)))
    # An invertible Latin square on each edge need not be a difference.
    addition = [tuple(int((x+y) % 3 == k) for k in range(3))
                for x, y in product(range(3), repeat=2)]
    example('Addition modulo three', (1, 1, 1), addition, (1, 1, 1))
    print('Source-pinned triangle and all auxiliary checks passed.')


if __name__ == '__main__':
    main()
