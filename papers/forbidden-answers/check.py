"""Exact finite checks and reproducible experiments for the paper.

The simulator sees the witnesses to answer queries and to score the result.
Neither the batch generator nor the decoder gets that information.
"""

from collections import Counter
from itertools import combinations, product
from math import ceil, exp, log
from random import Random

from batch import (allows, batch_bounds, decode_suffix, feedback_cost, make_batch,
                   multiply, suffix_queries)


def mask_support(weights):
    """Integer masses of all sets hit by an independent sequence of draws."""
    support = Counter({0: 1})
    for row in weights:
        out = Counter()
        for seen, mass in support.items():
            for j, weight in enumerate(row):
                out[seen | (1 << j)] += mass * weight
        support = +out
    return support


def profile(support, q):
    """Test all possible future sets and all integral thresholds."""
    out = {}
    for future in range(1 << q):
        counts = [0] * (q + 1)
        for seen, mass in support.items():
            counts[q - (seen | future).bit_count()] += mass
        total = 0
        for threshold, count in enumerate(counts):
            total += count
            out[future, threshold] = total
    return out


def check_occupancy():
    q = 3
    dist = [x for x in product(range(4), repeat=q) if sum(x) == 3]
    checks = 0
    for draws in product(dist, repeat=4):
        support = mask_support(draws)
        total = support.total()
        hits = [sum(v for mask, v in support.items() if mask >> i & 1)
                for i in range(q)]
        for subset in range(1, 1 << q):
            all_hit = sum(v for m, v in support.items() if m & subset == subset)
            bound = 1
            for i in range(q):
                if subset >> i & 1:
                    bound *= hits[i]
            assert all_hit * total ** (subset.bit_count() - 1) <= bound
            checks += 1
    print("independent draws: %d hit inequalities on %d laws" % (checks, len(dist)**4))

    # A test without the future set cannot transport the column's behavior.
    first, second = [profile(Counter({mask: 1}), 4) for mask in (3, 12)]
    assert all(first[0, a] == second[0, a] for a in range(5))
    assert first[12, 0] == 1 and second[12, 0] == 0
    print("size-only test: two missing symbols in both prefixes, coverage 1 vs 0")


def check_extension():
    # Use two old sampled tuples of length 2 over an alphabet of size 3.
    # Choose the next law based on the old ensemble, then check every future.
    q = 3
    laws = [v for v in product(range(4), repeat=q) if sum(v) == 3]
    count = 0
    for choice, pi in enumerate(laws):
        prior = mask_support([pi, pi])
        P = profile(prior, q)
        for old in product(prior, repeat=2):
            sample = Counter(old)
            E = profile(sample, q)
            err = max(E[k] * prior.total() - 2 * P[k] * sample.total() for k in P)
            assert err >= 0  # some tests have probability zero
            rho = laws[(choice + 3 * old[0] + old[1]) % len(laws)]
            for size in (1, 2):
                new = mask_support([rho] * size)
                extended = Counter()
                for s in old:
                    for mask, weight in new.items():
                        extended[s | mask] += weight
                actual = profile(extended, q)
                exact = profile(mask_support([pi, pi] + [rho] * size), q)
                for k, v in actual.items():
                    future, threshold = k
                    assert v == sum(w * E[future | mask, threshold]
                                    for mask, w in new.items())
                    assert v * prior.total() <= (2 * exact[k] * sample.total()
                                                 + err * new.total())
                    count += 1
                assert extended.total() == sample.total() * new.total()
    # Enumerate arbitrary continuations after freezing one symbol.
    freezes = 0
    for seen in range(256):
        missing = 8 - seen.bit_count()
        for extra in range(256):
            if extra.bit_count() + 2 > missing:
                continue
            for value in range(8):
                assert (seen | extra | (1 << value)) != 255
                freezes += 1
    print("extension: %d conditional tests, %d safe freezes" % (count, freezes))


def check_budget():
    # A conservative upper bound on the number of phases suffices.
    # Check magnitudes in log space, without building any large ensembles.
    for exponent, alpha in [(90, 1/3), (240, 0.4), (600, 0.45)]:
        lnq = exponent * log(10)
        lnK = (1 - alpha) * lnq
        lnr = log(33) + alpha * lnq
        lnH = lnK - lnr - log(128)
        assert lnH > log(100 * lnq)
        assert lnr + log(lnq) - exp(lnH)/8 < -log(2)
        tau = 1/lnq**2
        fraction = 1 - exp(lnr - lnq) / tau
        loss = log(fraction) - ((1 + 2*tau) / fraction - 1) * (alpha*lnq + 1)
        assert loss > log(0.9)
    print("scale checks: lower bounds on H and retained mass at 3 large alphabets")


def check_field():
    cases = 0
    for d in (2, 6):
        g = (1 << d) | (1 << (d // 2)) | 1
        for x, y in product(range(1 << d), repeat=2):
            product_poly = 0
            for i in range(d):
                if y >> i & 1:
                    product_poly ^= x << i
            while product_poly.bit_length() > d:
                product_poly ^= g << (product_poly.bit_length() - d - 1)
            assert product_poly == multiply(x, y, d)
            assert bool(product_poly) == bool(x and y)
            cases += 1
    print("binary field: %d products compared with long division" % cases)


def check_schedules():
    runs = 0
    for size, q in ((4, 2), (5, 3), (5, 4), (6, 5)):
        queries = list(suffix_queries(size, q))
        assert len(queries) == batch_bounds(size, q)[1]
        for hidden in range(1, 1 << size):
            legal = []
            for anchor in queries:
                active = [j for j, x in enumerate(anchor) if hidden >> x & 1]
                if hidden >> (anchor[-1] + 1):
                    active.append(q - 1)
                legal.append([d for d in range(q) if active != [d]])
            for response in product(*legal):
                result = decode_suffix(size, q, dict(zip(queries, response)))
                assert len(result) == q - 1 and any(hidden >> x & 1 for x in result)
                runs += 1
    print("suffix scheme: %d legal set/transcript pairs" % runs)
    for n in (4, 8, 12, 16, 20):
        q = 1 << n.bit_length()
        lo, hi = batch_bounds(1 << n, q)
        print("n=%d q=%d: feedback %d, one batch %d..%d bits to write the count"
              % (n, q, feedback_cost(1 << n, q), lo.bit_length(), hi.bit_length()))


def check_isolation():
    cases = 0
    for level in (1, 2, 3):
        equations = list(product(product(range(4), range(2)), repeat=level))
        masks = [sum(1 << x for x in range(4) if allows(eq, x)) for eq in equations]
        for hidden in range(1, 16):
            size = hidden.bit_count()
            denom = 1 << level
            successes = sum((hidden & m).bit_count() == 1 for m in masks)
            assert successes * denom**2 >= len(masks) * size * (denom - size + 1)
            if denom < 4 * size <= 2 * denom:
                assert successes * 8 >= len(masks)
            cases += 1
    print("isolation: %d level/set pairs over all affine filters" % cases)


def check_all_answers():
    # Compute the exact reachable prefix sets using intersections.
    # This folds together answer strings leading to the same set of prefixes.
    for n, q in ((4, 3), (6, 4), (7, 8)):
        plan = make_batch(n, q, Random(50 + q), singleton=True, block=1)
        # Work with just the first 3 maps at each depth for this test.
        # With more maps the maximum survivor count can only decrease.
        depth = 4
        states = {1}
        for layer in plan.layers[:depth]:
            length = layer[0].length
            states = {sum(3 << (2*i) for i in range(1 << (length-1))
                          if mask >> i & 1) for mask in states}
            for f in layer[:3]:
                masks = [sum(1 << i for i in range(1 << length) if f.label(i) != d)
                         for d in range(q)]
                states = {state & m for state in states for m in masks}
        # Independently intersect the full-word preimages in reverse order.
        full = {(1 << (1 << depth)) - 1}
        for layer in reversed(plan.layers[:depth]):
            for f in reversed(layer[:3]):
                masks = [sum(1 << x for x in range(1 << depth)
                             if f.label(x >> (depth - f.length)) != d)
                         for d in range(q)]
                full = {state & m for state in full for m in masks}
        assert states == full
        print("first 4 bits, q=%d: %d answer strings, %d distinct sets, max list %d"
              % (q, q**12, len(states), max(m.bit_count() for m in states)))


def respond(plan, words, strict=True):
    """Simulate a greedy legal reply. With strict=False only singleton filters count."""
    output = []
    isolated = 0
    for equations in plan.filters:
        actual = [x for x in words if allows(equations, x)]
        isolated += len(actual) == 1
        if not strict and len(actual) != 1:
            # Deliberately incompatible with the strong rule on some filters.
            output.append([[0] * len(layer) for layer in plan.layers])
            continue
        pending, depth, rows = [0], 0, []
        for maps in plan.layers:
            t = maps[0].length
            pending = [x for old in pending for x in range(old << (t-depth),
                                                           (old + 1) << (t-depth))]
            row = []
            for f in maps:
                labels = {f.label(x >> (plan.n - t)) for x in actual}
                image = [f.label(x) for x in pending]
                freq = Counter(image)
                d = min((i for i in range(plan.q) if labels != {i}), key=lambda i: freq[i])
                assert labels != {d}
                row.append(d)
                pending = [v for v, label in zip(pending, image) if label != d]
            rows.append(row)
            depth = t
            if len(pending) >= plan.cap:
                pending = []
        output.append(rows)
    return output, isolated


def experiments():
    for q in (3, 4, 8):
        n = 6
        plan = make_batch(n, q, Random(129 + q))
        rng = Random(2471)
        results = []
        for size in (1, 2, 7, 16, 63):
            hidden = set(rng.sample(range(1 << n), size))
            answers, isolated = respond(plan, hidden, strict=False)
            result = plan.decode(answers)
            assert isolated and hidden.intersection(result)
            results.append((isolated, len(result)))
        print("n=6 q=%d: %d queries, (isolations, list size) %s"
              % (q, plan.queries, results))
    for n, q in ((8, 3), (10, 4), (12, 8)):
        plan = make_batch(n, q, Random(800 + n), singleton=True)
        hidden = {((1 << n) - 1) // 3}
        answers, isolated = respond(plan, hidden)
        result = plan.decode(answers)
        assert isolated == 1 and hidden.issubset(result)
        assert any(f.degree for layer in plan.layers for f in layer)
        print("singleton n=%d q=%d: %d queries, greedy list %d, cap %d"
              % (n, q, plan.queries, len(result), plan.cap))


def check_information():
    """Compute each conditional information directly, with no Monte Carlo."""

    q = 3
    # Hidden sets of three elements, all 20 monotone predicates on them.
    monotone = [t for t in range(256)
                if all(not (t >> s & 1) or t >> (s | bit) & 1
                       for s in range(8) for bit in (1, 2, 4))]
    assert len(monotone) == 20
    scales = []
    for j in range(8, -4, -1):
        p = 1 - exp(-2.0**(-j))
        scales.append([p**s.bit_count() * (1 - p)**(3 - s.bit_count()) for s in range(8)])
    cases = 0
    peak = 0
    for predicates in product(monotone, repeat=q):
        sets = [tuple(i for i, t in enumerate(predicates) if t >> s & 1)
                for s in range(8)]
        preferred = 0
        for weights in scales:
            if sum(w for w, active in zip(weights, sets) if active) >= 0.5:
                preferred = next((i for i in range(q)
                                  if sum(w for w, active in zip(weights, sets)
                                         if i in active) >= 0.125), 0)
                break
        rest = [i for i in range(q) if i != preferred]
        total_info = 0
        for weights in scales:
            rare = [sum(w for w, active in zip(weights, sets) if active == (i,))
                    for i in rest]
            u = sum(rare)
            # P(answer = rest[0]) uses half the baseline mass and every
            # compulsory transfer away from a unique viable rest[1].
            p0 = 0.5 * (1 - u) + rare[1]
            entropy = -sum(p * log(p) for p in (p0, 1 - p0) if p > 0)
            info = entropy - (1 - u) * log(2)
            assert -1e-12 <= info <= u * log(2) + 1e-12
            total_info += info
            cases += 1
        peak = max(peak, total_info)
    print("information: %d query/scale pairs, largest sum %.6f nats" % (cases, peak))


def occupancy_experiment():
    """Exact counts for one column with iid uniform draws, no simulated codes."""
    for q in (8, 16, 32, 64, 128, 256):
        length = ceil(q * log(q) / 3) + 1
        counts = [1] + [0] * q
        for _ in range(length):
            counts = [j * counts[j] + ((q - j + 1) * counts[j-1] if j else 0)
                      for j in range(q+1)]
        assert sum(counts) == q**length
        p = counts[q] / q**length
        assert counts[q] * q**(length*(q-1)) <= (q**length - (q-1)**length)**q
        print("uniform coverage: q=%d k=%d probability %.6g" % (q, length, p))



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions by running without -O")
    check_occupancy()
    check_extension()
    occupancy_experiment()
    check_information()
    check_budget()
    check_field()
    check_schedules()
    check_isolation()
    check_all_answers()
    experiments()
