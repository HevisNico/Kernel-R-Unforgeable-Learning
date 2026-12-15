"""Independent direct replays and a larger, vectorized forward check.

Only the integer interval check certifies enclosures. Binary64 diagnostics
and simulated state rounding here are empirical.
"""

from math import exp

import numpy as np

from fixture import catalogue


def direct(data, word, initial, policy):
    """Use the flat stream and compute the mean logistic gradient by row."""
    assert policy in ("original", "pinned", "compact")
    rows = data.order(word, remove=(policy == "compact"))
    w = initial
    trace = []
    for offset in range(0, len(rows), 2):
        batch = rows[offset:offset+2]
        if policy == "pinned":
            batch = [u for u in batch if u != data.anchor[0]]
        gradient = 0.0
        for signed in batch:
            x, y = abs(float(signed)), 1 if signed > 0 else -1
            gradient -= y*x/(1+exp(y*x*w))
        w -= 2*gradient/len(batch)
        trace.append(w)
    return trace, 1/(1+exp(-5*w))


def forward(data, initial, fractional_bits=None):
    """Share prefixes across all words. Bit zero selects the first pair."""
    exact = data.order(0, remove=True)
    assert all(float(u).as_integer_ratio() == (u.numerator, u.denominator)
               for u in exact)
    scale = None if fractional_bits is None else 2.0**fractional_bits

    def update(w, u, v):
        value = w+(u/(1+np.exp(u*w))+v/(1+np.exp(v*w)))
        return np.rint(value*scale)/scale if scale is not None else value

    w = np.array([float(initial)])
    for u, v in data.warm:
        w = update(w, float(u), float(v))
    carry = np.array([float(data.anchor[1])])
    for pair in data.pairs:
        u, v = map(float, pair)
        w = np.concatenate((update(w, carry, u), update(w, carry, v)))
        carry = np.concatenate((np.full_like(carry, v), np.full_like(carry, u)))
    w = update(w, carry, float(data.last))
    yield 1/(1+np.exp(-5*w))
    for u, v in data.gain:
        w = update(w, float(u), float(v))
        yield 1/(1+np.exp(-5*w))


def compare():
    runs = 0
    for n in range(4, 10):
        for m in (0, 1, catalogue(n).k-2):
            data = catalogue(n, m)
            rows = data.order(0, remove=False)
            anchor = data.anchor[0]
            for initial in (-1.0, 0.0, 1.0):
                original = direct(data, 0, initial, "original")
                pinned = direct(data, 0, initial, "pinned")
                scores = list(forward(data, initial))[-1]
                for word, score in enumerate(scores):
                    actual = data.order(word, remove=False)
                    assert sorted(actual) == sorted(rows)
                    assert data.order(word, remove=True) == [u for u in actual if u != anchor]
                    assert original == direct(data, word, initial, "original")
                    assert pinned == direct(data, word, initial, "pinned")
                    _, compact = direct(data, word, initial, "compact")
                    assert abs(compact-score) < 1e-11
                    runs += 1
    print("Direct word/start/suffix comparisons:", runs)


def census(n, rounded):
    data = catalogue(n)
    size = 1 << n
    if rounded:
        # Even with an unquantized output, insufficient state precision
        # makes some histories agree at the cut.
        coarse_cut = next(forward(data, 0.0, n+data.k-1))
        assert np.unique(coarse_cut).size < size
    bits = n+data.k+9 if rounded else None
    for m, scores in enumerate(forward(data, 0.0, bits)):
        ordered = np.sort(scores)
        b = n+data.k-m
        separation = np.min(np.diff(ordered))*(1 << b)
        assert separation > 1
        fine = np.floor(ordered*(1 << b))
        assert np.all(fine[:-1] < fine[1:])
        coarse = np.floor(ordered*(1 << (b-1)))
        distinct = 1+np.count_nonzero(coarse[1:] != coarse[:-1])
        assert 8*distinct <= 7*size
        if m == 0 or m == data.k-2:
            print(n, "rounded" if rounded else "float64", m, b,
                  distinct, len(scores), f"{separation:.5f}")


def main():
    compare()
    print("n state m b bins_at_b-1 bins_at_b min_gap_in_b_cells")
    for n in (4, 8, 12, 16, 20):
        for rounded in (False, True):
            census(n, rounded)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
