"""Finite checks for 'What makes the next moment mine?' (Python 3.10+).

Only the last display uses rounded decimals. The large plane is never built.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random


def projective_graph(r):
    """Normalise the first nonzero coordinate to 1 over the prime field."""
    points = [(1, i, j) for i in range(r) for j in range(r)]
    points.extend((0, 1, i) for i in range(r))
    points.append((0, 0, 1))
    return [frozenset(j for j, y in enumerate(points)
                      if sum(a*b for a, b in zip(x, y)) % r == 0)
            for x in points]


def two_steps(graph):
    k = len(graph[0])
    assert len(graph) == k*k-k+1
    assert all(len(row) == k for row in graph)
    assert all(x in graph[y] for x, row in enumerate(graph) for y in row)
    return [[len(left & right) for right in graph] for left in graph]


def read_gap(pair, length, size):
    first, second = pair
    delta = (second-first) % length
    gap = min(delta, length-delta)
    return gap-1 if 1 <= gap <= size else None


def packet_checks(graph):
    """Compare exact laws of the ordered arrivals, including the veto."""
    size, k = len(graph), len(graph[0])
    length = 2*size*k
    phases = range(length)
    genuine = []
    donor = Counter()
    for row in graph:
        law = Counter((u, (u+sign*(y+1)) % length)
                      for y in row for u in phases for sign in (-1, 1))
        assert law.total() == 2*length*k
        assert all(count == 1 for count in law.values())
        for i in (0, 1):
            assert Counter(pair[i] for pair in law) == {u: 2*k for u in phases}
        genuine.append(law)
        donor.update(law)

    # Replacing either phase gives two independent uniform phases, even
    # conditional on the old state. A whole donor packet keeps its gap.
    single = Counter(product(phases, repeat=2))
    labels = {p: read_gap(p, length, size) for p in single}
    assert all(labels[p] == labels[p[::-1]] for p in single)
    ordinary = {p for p, y in labels.items() if y is not None}
    assert F(len(ordinary), single.total()) == F(1, k)
    assert set(donor) == ordinary
    assert all(count == k for count in donor.values())
    rates = (F(1), F(1, size), F(k, size))
    transitions = [[], [], []]
    for x, row in enumerate(graph):
        for case, law in enumerate((genuine[x], single, donor)):
            accepted = {p: count for p, count in law.items() if labels[p] in row}
            total = sum(accepted.values())
            assert F(total, law.total()) == rates[case]
            assert set(accepted) == set(genuine[x])
            assert all(count*len(genuine[x]) == total for count in accepted.values())
            counts = Counter()
            for pair, count in accepted.items():
                counts[labels[pair]] += count
            transitions[case].append({y: F(c, law.total()) for y, c in counts.items()})

    # Each schedule of three presentations has the same path law given
    # three pulses. The unnormalised mass keeps the cost of each exchange.
    for schedule in product(range(3), repeat=3):
        paths = {(x,): F(1, size) for x in range(size)}
        for case in schedule:
            paths = {path+(y,): mass*p for path, mass in paths.items()
                     for y, p in transitions[case][path[-1]].items()}
        survival = prod(rates[i] for i in schedule)
        assert len(paths) == size*k**3
        assert set(paths.values()) == {survival/(size*k**3)}
    print(f"  L={length}, ordinary/joint: one phase 1/{k},1/{size}"
          f"  both 1,{k}/{size}  schedules=27")


def repeat_bounds(size, k, h):
    recovery = F(size, k*k)**h
    unique = F(size-1, size)**h
    variation = sum(comb(h, j)*abs(F((k-1)**(h-j), k**h)
                                   - F((size-1)**(h-j), size**h))
                    for j in range(h+1))/2
    assert unique*(1-recovery) <= variation <= 1-recovery
    if k*recovery >= 1:
        assert variation == unique*(1-recovery)
    return recovery, variation, unique


def direct_check(counts, h, plane=True):
    """Sum over retained strings. Each positive multiplicity gives one
    correct full-path guess, regardless of how many paths share the string.
    """
    size, k = len(counts), counts[0][0]
    strings = size**(h+1)
    full = size*k**(2*h)
    feasible = mass = difference = 0
    for word in product(range(size), repeat=h+1):
        number = prod(counts[x][y] for x, y in zip(word, word[1:]))
        if plane:
            assert number == k**sum(x == y for x, y in zip(word, word[1:]))
        mass += number
        feasible += number > 0
        difference += abs(number*strings-full)
    assert mass == full
    recovery, variation = F(feasible, full), F(difference, 2*strings*full)
    best, least, _ = repeat_bounds(size, k, h)
    assert recovery+variation <= 1
    if plane:
        assert (recovery, variation) == (best, least)
    else:
        assert recovery < best and variation > least
    print(f"  h={h}, exact recovery={recovery}, TV={variation}, kR*<1={k*best < 1}")


def scale_check(graph):
    """Enumerate five-state strings. Compare genuine, independent and
    retrospectively completed inputs at both resolutions (page 18).
    """
    size, k = len(graph), len(graph[0])
    options = [[len(left & right) for right in graph] for left in graph]
    paths = Counter()
    filled = Counter()
    observed = Counter()
    independent = Counter()
    for word in product(range(size), repeat=5):
        e = word[::2]
        independent[e] += F(1, size**5)
        if all(y in graph[x] for x, y in zip(word, word[1:])):
            paths[word] = F(1, size*k**4)
            filled[word] = F(1, size**3 * options[e[0]][e[1]] * options[e[1]][e[2]])
            observed[e] += paths[word]
    assert sum(paths.values()) == sum(filled.values()) == 1
    assert sum(independent.values()) == sum(observed.values()) == 1
    coarse = sum(abs(observed[e]-independent[e]) for e in independent)/2
    fine = 1-sum(min(value, F(1, size**5)) for value in paths.values())
    completion = sum(abs(value-filled[word]) for word, value in paths.items())/2
    assert completion == coarse == repeat_bounds(size, k, 2)[1]
    assert fine == 1-F(k, size)**4 > completion
    print(f"Five positions: observed TV={fine}, even TV={coarse}, completed TV={completion}")


def majority(items):
    value, number = Counter(items).most_common(1)[0]
    assert 2*number > len(items)
    return value


def read_frame(rows, graph, length):
    """Vote on each field without access to labels or socket order."""
    x, u, v = map(majority, zip(*rows))
    y = read_gap((u, v), length, len(graph))
    return y is not None, y if y in graph[x] else None


def socket_check(graph):
    """A closed two-frame trial. Origin tags are only for the final count."""
    rng = Random(20270101)
    size, k = len(graph), len(graph[0])
    length = 2*size*k
    frames = [[(j, j)]*64 for j in range(2)]
    for step in range(64):
        outgoing = []
        for j, frame in enumerate(frames):
            x = majority([record for _, record in frame])
            y = rng.choice(sorted(graph[x]))
            u = rng.randrange(length)
            v = (u+rng.choice((-1, 1))*(y+1)) % length
            frames[j] = [(tag, record, u, v) for tag, record in frame]
            outgoing.append((x, u, v))
        frames[0][step], frames[1][step] = frames[1][step], frames[0][step]
        for j, frame in enumerate(frames):
            rows = [socket[1:] for socket in frame]
            rng.shuffle(rows)
            assert tuple(map(majority, zip(*rows))) == outgoing[j]
            ordinary, y = read_frame(rows, graph, length)
            assert ordinary and y is not None
            frames[j] = [(tag, y) for tag, *_ in frame]
    assert all(tag != j for j, frame in enumerate(frames) for tag, _ in frame)
    print("Two frames: 64 swaps, 128 pulses, no original socket on either frame")
    # Fixed controls, not probability estimates. Each field has one outlier.
    x, donor = 0, 1
    own = min(graph[x]-graph[donor])
    other = min(graph[donor]-graph[x])
    u = length//2
    packets = [(x, 0, own+1), (x, 0, u+other+1),
               (x, u, u+other+1), (donor, u, u+other+1)]
    expected = [(True, own), (False, None), (True, None), (True, other)]
    for data, result in zip(packets, expected):
        assert read_frame([data]*63 + [(2, 1, 0)], graph, length) == result
    print("Frame controls, intact / single / double / double with record: pass / fail / fail / pass")


def large_example():
    r, h = 65537, 32
    assert all(r % n for n in range(2, 257))
    k = r+1
    size = k*k-k+1
    recovery, variation, unique = repeat_bounds(size, k, h)
    assert k*recovery >= 1
    print(f"r={r}, k={k}, M={size}, L={2*size*k}, h={h}, readings={h+1}")
    values = {"R": recovery, "V": variation, "(1+V)/2": (1+variation)/2,
              "k/M": F(k, size), "1/k": F(1, k), "1/M": F(1, size),
              "iid unique": unique, "64k/M": F(64*k, size)}
    with localcontext() as ctx:
        ctx.prec = 48
        print("Analytic values (rounded to 16 decimal places)")
        for label, value in values.items():
            print(f"  {label} = {Decimal(value.numerator)/value.denominator:.16f}")
        print(f"  rho = {Decimal(k-1).sqrt()/k:.16f}")


def main():
    for r in (2, 3, 5, 7):
        graph = projective_graph(r)
        counts = two_steps(graph)
        assert all(count == (r+1 if x == y else 1)
                   for x, row in enumerate(counts) for y, count in enumerate(row))
        print(f"Plane r={r}, M={len(graph)}, k={r+1}, A^2 checked")
        if r <= 3:
            packet_checks(graph)
        for h in ((1, 2, 5) if r == 2 else (1, 2)):
            direct_check(counts, h)
    print("Seven-cycle with a loop at each vertex")
    alternate = [{(x+j) % 7 for j in (-1, 0, 1)} for x in range(7)]
    for h in (1, 2, 5):
        direct_check(two_steps(alternate), h, plane=False)
    scale_check(projective_graph(2))
    socket_check(projective_graph(7))
    large_example()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
