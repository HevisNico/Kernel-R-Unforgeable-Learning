#!/usr/bin/env python3
"""Exhaustive small checks for the NOT dependency bounds.

Run with Python 3.10+ and assertions enabled. Numbers encode NOT vectors
with the first gate most significant. A graph is a tuple of masks on
earlier bits, one per gate. No external dependencies or random choices.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are active.")


def graphs(r):
    yield from product(*(range(1 << i) for i in range(r)))


def gaps(graph):
    return [i - mask.bit_count() for i, mask in enumerate(graph)]


def rank_count(graph):
    levels = 1
    for i, mask in enumerate(graph):
        if mask == (1 << i) - 1:
            levels *= 2
        else:
            levels += 1 << mask.bit_count()
    return levels


def legal_pair(a, b, graph):
    """Can the earlier state a precede b on an increasing input chain?"""
    for i, mask in enumerate(graph):
        j = len(graph) - 1 - i
        if not (a >> j) & 1 and (b >> j) & 1:
            if not ((a & ~b) >> (j+1)) & mask:
                return False
    return True


def exhaustive_traces(graph):
    """Check all subsequences of the descending list of distinct states.

    ok[S] tests the subset S of states in descending order. Add the lowest
    state last and test it against every earlier state by one bitwise AND.
    """
    n = 1 << len(graph)
    forbidden = [sum(1 << a for a in range(b+1, n)
                     if not legal_pair(a, b, graph)) for b in range(n)]
    ok = bytearray(1 << n)
    ok[0] = 1
    best = 0
    for s in range(1, 1 << n):
        low = s & -s
        if ok[s ^ low] and not (forbidden[low.bit_length()-1] & s):
            ok[s] = 1
            best = max(best, s.bit_count())
    return best, len(ok)-1


def check_graphs():
    count = tests = 0
    for r in range(1, 5):
        b = 1 << (r-1)
        maxima = [0]*(r*(r-1)//2+1)
        for graph in graphs(r):
            count += 1
            best, cases = exhaustive_traces(graph)
            tests += cases
            missing = gaps(graph)
            g = sum(missing)
            upper = rank_count(graph)
            assert best <= upper <= b + (b >> g)
            if any(u >= 2 and any(missing[:i]) for i, u in enumerate(missing)):
                assert upper <= b
            maxima[g] = max(maxima[g], best)
        assert maxima[:r] == [b + (b >> g) for g in range(r)]
        print(f"r={r}, maximum trace lengths by missing-pair count: {maxima}")
    print(f"{count} ordered graphs and {tests:,} nonempty state subsets checked")


def select(state, mask):
    """Pack the selected coordinates of a prefix into a table index."""
    index = 0
    while mask:
        bit = mask & -mask
        index = 2*index + int(bool(bit & state))
        mask ^= bit
    return index


def evaluate(tables, graph):
    """Treat all monotone table entries as independent Boolean inputs."""
    rank = state = 0
    for i, mask in enumerate(graph):
        width = 1 << mask.bit_count()
        row = tables & ((1 << width)-1)
        tables >>= width
        gate_input = (row >> select(state, mask)) & 1
        if mask == (1 << i)-1:
            rank = 2*rank + gate_input
        else:
            rank += row.bit_count()
        state = 2*state + 1 - gate_input
    return rank, state


def check_ranks():
    vertices = edges = 0
    for r in range(1, 5):
        for graph in graphs(r):
            bits = sum(1 << mask.bit_count() for mask in graph)
            maximum = rank_count(graph)
            results = [evaluate(x, graph) for x in range(1 << bits)]
            vertices += len(results)
            for x, (rank, state) in enumerate(results):
                assert 0 <= rank < maximum
                for j in range(bits):
                    if (x >> j) & 1:
                        continue
                    next_rank, next_state = results[x | (1 << j)]
                    assert rank <= next_rank
                    assert rank < next_rank or state == next_state
                    edges += 1
    print(f"{vertices:,} table assignments and {edges:,} increasing edges checked")


def extremal(r, g):
    """Last gate sees the first r-1-g bits. Split the first prefix of each group."""
    graph = tuple((1 << i)-1 for i in range(r-1)) + (((1 << (r-1))-1) >> g << g,)
    states = []
    for prefix in reversed(range(1 << (r-1))):
        if prefix % (1 << g) == (1 << g)-1:
            states.append(2*prefix+1)
        states.append(2*prefix)
    assert sum(gaps(graph)) == g
    assert len(states) == (1 << (r-1)) + (1 << (r-1-g))
    return graph, states


def realize(graph, states, rank):
    """Evaluate the monotone DNF feeding each NOT gate, then the rank selectors."""
    prefix = 0
    for i, mask in enumerate(graph):
        j = len(graph)-1-i
        gate_input = any(not ((s >> j) & 1)
                         and not ((s >> (j+1)) & mask & ~prefix)
                         for s in states[:rank+1])
        prefix = 2*prefix + int(not gate_input)
    assert prefix == states[rank]
    active = [j for j, s in enumerate(states) if j <= rank and not (s & ~prefix)]
    assert active == [rank]
    return active[0]


def check_converse():
    levels = points = functions = 0
    for r in range(1, 9):
        b = 1 << (r-1)
        n, cutoff = 4*b-1, 2*b-3
        for g in range(r):
            graph, states = extremal(r, g)
            decoded = [realize(graph, states, j) for j in range(len(states))]
            levels += len(states)
            if r < 2:
                continue
            # A flat circuit with one NOT per coordinate of y, and the
            # truth-table DNF for an arbitrary function on up to three bits.
            width = min(3, b >> g)
            for y in range(1 << width):
                for padding_weight in range(n-width+1):
                    w = y.bit_count() + padding_weight
                    # Count the actual thresholds that feed the gate DNFs.
                    rank = sum(w >= 2*j-1 for j in range(1, b))
                    rank += sum(w > cutoff and y.bit_count() >= j
                                for j in range(1, width+1))
                    k = decoded[rank]
                    points += 1
                    if k < b-1:
                        assert w <= cutoff and (w >= 2*k) == (w % 2 == 0)
                    elif w <= cutoff:
                        assert w == cutoff and w % 2
                    else:
                        # At the active upper level the complementary rail
                        # of bit i is a threshold on all the other bits.
                        j = k - (b-1)
                        complements = sum(1 << i for i in range(width)
                                          if (y & ~(1 << i)).bit_count() >= j)
                        terms = [z for z in range(1 << width)
                                 if not z & ~y and not (~z & ~complements & ((1 << width)-1))]
                        assert terms == [y]
                        functions += 1 << (1 << width)
    print(f"{levels:,} decoded levels, {points:,} input/weight cases, "
          f"{functions:,} upper truth-table cases covered")


if __name__ == "__main__":
    check_graphs()
    check_ranks()
    check_converse()
    print("All NOT dependency checks passed.")
