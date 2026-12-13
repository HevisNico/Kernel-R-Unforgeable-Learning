"""List decoding for a selector whose output address can change on each call.

The formula and its verifier are parameters of the oracle and verify callbacks.
A bound on the number of oracle random bits allows the same tape to be replayed.
All vector arithmetic in the character calculation is modulo three.
"""
from collections import defaultdict
from itertools import product
from math import ceil, log


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True)) % 3


def trits(rng, n):
    return tuple(rng.randrange(3) for _ in range(n))


def exact_mass(g, d, prefix):
    """Exponential reference implementation for small dimensions.

    Sum of squared Fourier magnitudes over extensions of prefix. For counts
    a,b,c the squared norm of a+b*omega+c*omega^2 is a^2+b^2+c^2-ab-bc-ca.
    """
    hist = defaultdict(lambda: [0, 0, 0])
    k = len(prefix)
    for x in product(range(3), repeat=d):
        if g(x):
            hist[x[k:]][dot(x[:k], prefix)] += 1
    energy = sum(a*a + b*b + c*c - a*b - b*c - c*a for a, b, c in hist.values())
    return energy / (3 ** (d + k))


def sample_mass(g, d, prefix, rng, samples):
    """Average two calls with one common suffix. The summands lie in [-1/2,1]."""
    score = 0
    k = len(prefix)
    for _ in range(samples):
        z = trits(rng, d - k)
        u = trits(rng, k)
        if not g(u + z):
            continue
        v = trits(rng, k)
        if g(v + z):
            score += 2 if dot(prefix, u) == dot(prefix, v) else -1
    return score / (2 * samples)


def heavy(g, d, tau, rng, *, exact=False):
    """Return a list covering all magnitudes >= tau with probability >= 3/4.

    Abort on overflow to enforce a worst-case polynomial bound in sampled
    mode. Exact mode is an exhaustive reference used only in the tests.
    """
    assert d > 0 and 0 < tau <= 1
    cap = ceil(4 / tau**2)
    budget = 3 * d * cap
    samples = ceil(32 * log(8 * budget) / tau**4)
    frontier = [()]
    for _ in range(d):
        kept = []
        for parent in frontier:
            for digit in range(3):
                prefix = parent + (digit,)
                mass = (exact_mass(g, d, prefix) if exact
                        else sample_mass(g, d, prefix, rng, samples))
                if mass >= tau**2 / 2:
                    kept.append(prefix)
        if len(kept) > cap:
            return []
        frontier = kept
    return frontier


def recover(d, events, delta, select, verify, rng, tape_bits=0, *, exact=False):
    """Conditional witness search. Does not read the witness.

    select(r,s,tape) returns an event (side, coordinate, truth) or None.
    Coordinates can name arbitrary Boolean IDs observed in the public board.
    events lists each allowed event once. verify(w) must check the actual
    formula. A useful selector is a hypothesis, not implemented here.
    """
    assert 0 < delta <= 1/3 and d > 0 and events
    tau = 3 * delta / (4 * len(events))
    for _ in range(ceil(4 / tau)):
        event = rng.choice(events)
        local = trits(rng, d)
        tape = rng.getrandbits(tape_bits)

        def g(remote):
            r, s = (local, remote) if event[0] == 0 else (remote, local)
            return int(select(r, s, tape) == event)

        for word in heavy(g, d, tau, rng, exact=exact):
            if word[-1] == 1 and 2 not in word[:-1] and verify(word[:-1]):
                return word[:-1]
    return None
