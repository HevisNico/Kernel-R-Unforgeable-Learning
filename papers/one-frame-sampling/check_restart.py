"""Finite checks for 'When can a system start over?' Python 3.9+.

Use exact integer or rational weights. Run without -O so assertions are enabled.
No finite test can certify the infinite-horizon series criterion.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod


def cdf(c, k):
    return Q(k, k + c)


def u(c, n):
    return prod((cdf(c, j) for j in range(1, n + 1)), start=Q(1))


def last_tail(c, b, n):
    # U_(b+n) / U_b using successive ratios from (2).
    return prod((Q(b + j, b + j + c - 1) for j in range(1, n + 1)), start=Q(1))


def identities():
    count = 0
    for c in [Q(3, 2), 2, 3, 4, 8]:
        for b in range(9):
            for n in range(15):
                tail = last_tail(c, b, n)
                mass = u(c, b + n) / u(c, b) * Q(c - 1, b + c)
                assert tail - last_tail(c, b, n + 1) == mass
                if c == 2:
                    assert tail == Q(b + 1, b + n + 1)
                    assert u(c, 2*b) / u(c, b) == Q(b + 2, 4*b + 2)
                count += 1
    print(f"Last-visit identities verified on {count} parameter triples.")
    b, n = 99, 9900
    # Closed form u(k) at c=2, to avoid a long product.
    fixed = Q((b + 1)*(b + 2), (n + b + 1)*(n + b + 2))
    optimal = Q(b + 1, b + n + 1)
    triggered = optimal * u(2, 2*b) / u(2, b)
    assert (fixed, triggered, optimal) == (Q(101, 1000100), Q(101, 39800), Q(1, 100))
    for label, x in zip(("Immediate", "First clear group", "Full information"),
                        (fixed, triggered, optimal)):
        print(f"  {label:<18} {str(x):>12}   {float(100*x):.4f}%")


def retrospective_confidence():
    """Compute first 99% confidence crossing from exact renewal probabilities."""
    p = Q(1, 2)
    target = Q(99, 100)
    r = [Q(1)]
    first = [Q(0)]
    visits = [Q(2, (k + 1)*(k + 2)) for k in range(101)]
    for n in range(1, 101):
        # Decomposition by last visit before or at n.
        r.append(1 - sum(visits[k]*r[n-k] for k in range(1, n+1)))
        # Cross-check by the first strictly positive return.
        first.append(visits[n] - sum(first[k]*visits[n-k] for k in range(1, n)))
        assert r[n] == 1 - sum(first) and p < r[n] < r[n-1]
    g = next(i for i, t in enumerate(r) if p/t >= target)
    expected = sum(r[:g]) / r[g]
    assert g == 91 and Q(94235, 1000) < expected < Q(94245, 1000)
    print("Conditional confidence for c=2 without pauses.")
    for i in [0, g-1, g]:
        print(f"  gap {i:2}: {float(100*p/r[i]):.6f}%")
    print(f"  First 99% crossing at {g}, mean announcement date {float(expected):.6f}.")


def truncated_law(c, horizon):
    # A lifetime beyond the observation horizon is indistinguishable from h+1.
    return ([cdf(c, k) - cdf(c, k-1) for k in range(1, horizon+1)]
            + [1 - cdf(c, horizon)])


def one_attempt(c, b, n, m):
    """Only candidate indices n,...,m. Examine the block of b recent receivers."""
    h = m + 2*b
    weights = truncated_law(c, h)
    hit = success = total = Q(0)
    count = 0
    for ds in product(range(1, h+2), repeat=m+b):
        probability = prod(weights[d-1] for d in ds)
        total += probability

        def done(k, time):
            return all(i + d <= time for i, d in enumerate(ds[:k]))

        for j in range(n, m+1):
            if done(j, j+b):
                hit += probability
                if done(j+b, j+2*b):
                    success += probability
                break
        count += 1
    assert total == 1 and hit > 0
    assert success == hit * u(c, 2*b) / u(c, b)
    print(f"  c={c} b={b} n={n} m={m}  {count:5} paths   "
          f"P(clear | trigger) = {success/hit}")
    return count


def clear_positions(lifetimes, pauses, a=0):
    """Record all indices where the first n-a have gone by the next installation."""
    now = 0
    end = []
    hits = set()
    for i, (d, w) in enumerate(zip(lifetimes, pauses), 1):
        end.append(now + d)
        now += 1 + w
        if all(t <= now for t in end[:max(0, i-a)]):
            hits.add(i)
    return hits


def paths_and_schedules():
    """Pathwise check for one total budget and all 4-index schedules."""
    m, b = 4, 2
    schedules = [s for s in product(range(b+1), repeat=m) if sum(s) <= b]
    paths = 0
    for ds in product(range(1, m+b+2), repeat=m):
        free = set()
        for w in schedules:
            hits = clear_positions(ds, w)
            assert hits <= clear_positions(ds, w, a=1)
            free.update(hits)
        # Compare actual schedules with the unpaused process of page 4.
        oracle = set()
        residual = 0
        for n, d in enumerate(ds, 1):
            residual = max(residual - 1, d - 1)
            if residual <= b:
                oracle.add(n)
        assert free == oracle
        paths += 1
    print(f"Feasible free boundaries agree with M_n <= b on all {paths} paths "
          f"over {len(schedules)} schedules ({paths * len(schedules)} pairs).")


def two_windows(c):
    """Page 10. Run a second search after a history-dependent first pause.

    Test at installations 2 and 3, then 5 and 6. Each window offers one
    pause of length one. Observe whether all but the newest have gone.
    Use integer weights to avoid rounding when conditioning on past trials.
    """
    from collections import Counter
    from math import lcm

    # Six installations and at most two pause slots. Receiver i (zero-based)
    # cannot start before i. Aggregate all departures later than time eight.
    laws = [truncated_law(c, 8-i) for i in range(6)]
    den = lcm(*(p.denominator for law in laws for p in law))
    weights = [[int(p*den) for p in law] for law in laws]
    total, wins = Counter(), Counter()
    paths = mass = 0

    for ds in product(*(range(1, len(law)+1) for law in laws)):
        weight = prod(table[d-1] for table, d in zip(weights, ds))
        paths += 1
        mass += weight
        now, last_exit = 0, 0
        history = []
        for n, d in enumerate(ds, 1):
            if n in (1, 4):
                result = None
            old_exit = last_exit
            last_exit = max(last_exit, now + d)
            now += 1
            if n in (2, 3, 5, 6) and result is None and old_exit <= now:
                key = (tuple(history), n)
                total[key] += weight
                now += 1
                result = (n, last_exit <= now)
                if result[1]:
                    wins[key] += weight
            if n in (3, 6):
                # If an unpaused trial could trigger, the real one must have
                # triggered by the end of that window (possibly earlier).
                for j in (n-2, n-1):
                    if all(i + ds[i] <= j+1 for i in range(j)):
                        assert result is not None and result[0] <= j+1
                history.append(result)
    assert mass == den**6
    assert {hist[0] for hist, n in total if n >= 5} == {
        None, (2, False), (2, True), (3, False), (3, True)
    }
    for key, weight in total.items():
        assert Q(wins[key], weight) == u(c, 2)/u(c, 1)
    print(f"Two windows, c={c}: {paths} paths, {len(total)} trigger histories, "
          f"conditional success {u(c, 2)/u(c, 1)} in every group.")


def first_positive():
    """Page 13. Check the first-answer reduction including mid-pause stops.

    A deterministic controller specifies a pause schedule along its all-no
    path. Until the first possible yes, any policy with that path must
    follow it. Compare stopping immediately on yes to finishing the pause.
    """
    checked = mid_pause = 0
    for ds in product(range(1, 8), repeat=4):
        for w in product(range(3), repeat=4):
            if sum(w) > 2:
                continue
            for a in range(3):
                # Query from index two, never ignoring more than n.
                clear = clear_positions(ds, w, a) - {1}
                first = min(clear, default=None)
                now, ends = 0, []
                actual = None
                for n, (d, slots) in enumerate(zip(ds, w), 1):
                    ends.append(now+d)
                    now += 1
                    if n >= 2:
                        for k in range(slots+1):
                            if all(end <= now+k for end in ends[:n-a]):
                                actual = n
                                mid_pause += int(0 < k < slots)
                                break
                    if actual is not None:
                        break
                    now += slots
                assert first == actual
                checked += 1
    assert mid_pause > 0
    print(f"First positive: {checked} comparisons, {mid_pause} strictly inside a pause.")


def three_acts():
    """All deterministic policies, including dependence on all earlier observations.

    After act 1 there is an observation but no pause. The sole decision is
    whether to spend the one pause after act 2 or after act 3. Spending any
    unused time after act 3 cannot hurt. Randomization cannot improve the max.
    """
    cases = list(product((1, 2, 4), repeat=3))
    scores = {}
    schedules = [(0, 1, 0), (0, 0, 1)]
    for ds in cases:
        scores[ds] = [int(bool(clear_positions(ds, w) & {2, 3})) for w in schedules]
    print("Three acts with durations uniformly distributed on {1, 2, 4}.")

    def best(name, observe):
        signals = sorted({observe(ds) for ds in cases})
        high = 0
        for bits in product((0, 1), repeat=len(signals)):
            policy = dict(zip(signals, bits))
            high = max(high, sum(scores[ds][policy[observe(ds)]] for ds in cases))
        print(f"  {name:<20} {high}/27 over {2**len(signals)} observation-based rules")
        return high

    def empty_history(ds):
        return ds[0] == 1, (ds[0] <= 2 and ds[1] == 1)

    fixed = best("Fixed", lambda ds: ())
    empty = best("Empty observations", empty_history)
    count = best("Exact counts", lambda ds: (int(ds[0] > 1),
                                             int(ds[0] > 2) + int(ds[1] > 1)))
    recent = best("Age observation", lambda ds: (empty_history(ds), ds[0] <= 2))
    simple = sum(scores[ds][int(ds[0] > 2)] for ds in cases)
    oracle = sum(max(scores[ds]) for ds in cases)
    print(f"  {'Full information':<20} {oracle}/27 by pathwise maximum")
    assert count == empty
    assert scores[(2, 2, 4)] == [1, 0] and scores[(4, 1, 2)] == [0, 1]
    assert (fixed, empty, recent, simple, oracle) == (14, 15, 16, 16, 16)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
    identities()
    retrospective_confidence()
    print("First positive answer over finite windows.")
    examples = [(2, 1, 1, 2), (2, 2, 1, 3), (3, 2, 1, 3), (2, 1, 2, 4)]
    paths = sum(one_attempt(*args) for args in examples)
    assert paths == 82468
    print(f"  {paths} weighted paths checked.")
    paths_and_schedules()
    for c in (2, 3):
        two_windows(c)
    first_positive()
    three_acts()
    print("All finite checks passed.")
