"""Finite examples for beneficiary.md. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def subsets(states):
    for size in range(len(states)+1):
        for chosen in combinations(states, size):
            yield frozenset(chosen)


def rank(states, probes, step, required, forbidden):
    """Minimum worst-case number of probes on each decidable set.

    step(s,q) lists (reply, successor) pairs. The state can record which
    observations have been consumed. An impossible reply needs no branch.
    """
    sets = list(subsets(states))
    rank_of = {b: 0 for b in sets if b.isdisjoint(required) or b.isdisjoint(forbidden)}
    successors = {}
    for b in sets:
        if b in rank_of:
            continue
        for q in probes:
            answers = {}
            for s in b:
                options = step(s, q)
                assert options
                for r, t in options:
                    assert t in states
                    answers.setdefault(r, set()).add(t)
            successors[b, q] = [frozenset(c) for c in answers.values()]

    depth = 0
    while True:
        layer = [b for b in sets if b not in rank_of and
                 any(all(c in rank_of for c in successors[b, q]) for q in probes)]
        if not layer:
            break
        depth += 1
        rank_of.update((b, depth) for b in layer)

    # Check the dual certificate on every unresolved subset.
    for b in sets:
        if b not in rank_of:
            assert b & required and b & forbidden
            assert all(any(c not in rank_of for c in successors[b, q]) for q in probes)
    return rank_of


def views():
    # Opposite products of the four rigid velocities sum to twice |V|^2.
    words = frozenset(x for x in product((1, -1), repeat=4)
                      if x[0]+x[2] >= 0 and x[1]+x[3] >= 0)
    even = {x for x in words if prod(x) == 1}
    odd = words - even
    assert (len(even), len(odd)) == (5, 4)
    proposals = tuple(product((1, -1), repeat=4))

    # Each call here uses another fresh bank. No access to the fluid score.
    def equality(x, y):
        return [(x == y, x)]

    def votes(x, y):
        return [(tuple(a == b for a, b in zip(x, y)), x)]

    one_bit = rank(words, proposals, equality, even, odd)
    all_votes = rank(words, proposals, votes, even, odd)
    for b in subsets(words):
        assert one_bit[b] == min(len(b & even), len(b & odd))
        assert all_votes[b] == int(bool(b & even and b & odd))
    print("Physical words: 5 even, 4 odd. All 512 subsets checked.")
    print("Exact worst-case fresh banks for loop parity: 4 with equality, 1 with all votes.")


def delivery():
    # Two bodies, two role assignments and two phases of a one-use test.
    # All words are correct. A body observation is perfect in this example.
    states = frozenset(product(("D", "E"), (True, False), (0, 1)))

    def step(state, probe):
        body, _, spent = state
        if probe == "body":
            return [(body, state)]
        result = "spent" if spent else "match"
        return [(result, (body, state[1], 1))]

    probes = ("body", "vote")
    physical = {s for s in states if s[0] == "D"}
    personal = {s for s in states if s[1]}
    bodies = rank(states, probes, step, physical, states-physical)
    persons = rank(states, probes, step, personal, states-personal)
    assert bodies[states] == 1
    assert states not in persons
    for b in subsets(states):
        assert bodies[b] == int(bool(b & physical and b-physical))
        if any((body, True, p) in b and (body, False, p) in b
               for body, p in product(("D", "E"), (0, 1))):
            assert b not in persons
    print("All 256 sets of body, role and phase checked. Body decidable, role unresolved.")

    # Even perfect knowledge of the present role cannot decide delivery if
    # either endpoint remains possible *after* the final observation.
    single = frozenset(["known current role"])
    result = rank(single, ("recheck",), lambda s, q: [(s, s)], single, single)
    assert single not in result
    print("Unresolved delivery after the last observation: no exact decision.")


def tolerance():
    lower, error = Q(341, 384), Q(177, 500)
    midpoint = lower/2
    extra = midpoint-error
    assert extra == Q(8641, 96000)
    assert lower-error-Q(1, 2) == Q(1633, 48000)
    assert lower-error-extra == midpoint == error+extra
    for delta in (Q(1, 1000000), Q(1, 1000), Q(1)):
        assert lower-error-extra-delta < midpoint < error+extra+delta
    print(f"Score envelopes: midpoint {midpoint}, maximal extra error {extra}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    views()
    delivery()
    tolerance()
