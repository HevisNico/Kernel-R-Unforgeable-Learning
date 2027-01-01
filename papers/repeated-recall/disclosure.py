#!/usr/bin/env python3
"""Exact finite checks of disclosure under bounded and independent uniform errors.

A three-bit reader recovers the prefix through the requested address on every
call. At each of the seven possible internal prefixes its orientation is free.
Enumerate all 128 readers. An ordinary A between calls clears any residual.
The finite checks illustrate the general argument, not all adaptive readers.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache

from timing import H, W, ZERO, box, crossing, threshold

X, Y, Z = range(3)
MID = Q(1, 2)
INTERIOR = Q(7, 6)


def check_scale():
    """Use units L-F and origin F. The error radius is rho/2 in these units."""
    u = crossing(box('.21968', '.21969'), [(H, ZERO)] * 2)
    v = crossing(box('.65318', '.65319'), [(H, ZERO)])
    early, late = [tuple(1 + a for a in b) for b in (u, v)]
    fast = crossing(box('1.7305', '1.7306'), [(H, early), (W, late)])
    slow = crossing(box('1.8507', '1.8509'), [(W, early), (H, late)])
    converted = crossing(box('1.7041', '1.7042'), [(H, early), (H, late)])
    e0, e1 = threshold(slow, fast), threshold(slow, converted)
    assert 0 < e0[0] and INTERIOR * e0[1] < e1[0]
    # Hence a converted block is strictly below the overlap for both radii.
    assert W[1] < H[0]  # exact A distinguishes W+H from 2H


def isolate(state, port):
    """Port 0 is reached by a, port 1 by c. Return firing and the new state."""
    return (False, Z) if state == port else (True, state)


@lru_cache(None)
def outcomes(state, fast_bit, rho, canonical):
    """Return all possible (answer, new state) pairs with exact probabilities.

    Zero mass marks outcomes possible only at isolated points. The fast bit
    is X for acd and Y for abc. On overlap, probe its weak port in isolation.
    This reader uses only the first date and the subsequent firing indicator.
    """
    if state == Z:
        return {(fast_bit, Z): Q(1)}  # always below the overlap
    radius = rho / 2
    centre = int(state != fast_bit)
    lo, hi = centre - radius, centre + radius
    left, right = 1 - radius, radius
    assert lo <= left <= MID <= right <= hi
    if canonical:
        reports = [(MID, Q(1))]
    else:
        cuts = sorted({lo, left, right, hi})
        reports = [(x, Q(0)) for x in cuts]
        reports += [((a+b)/2, (b-a)/rho) for a,b in zip(cuts, cuts[1:])]
    result = defaultdict(Q)
    for date, mass in reports:
        after = state
        if date < left:
            answer = fast_bit
        elif date > right:
            answer = 1 - fast_bit
        else:
            fired, after = isolate(state, fast_bit)
            answer = 1 - fast_bit if fired else fast_bit
        result[answer, after] += mass
    assert sum(result.values()) == 1
    return dict(result)


def tour(policy, word, pattern, rho, canonical):
    """A complete cyclic schedule. Pattern is the set of converted blocks."""
    row = {pattern: Q(1)}
    for address in range(3):
        prefix = 1  # fresh reader, with a leading 1 for the empty prefix
        for i in range(address+1):
            fast_bit = (policy >> (prefix-1)) & 1
            bit = (word >> i) & 1
            nxt = defaultdict(Q)
            for mask, p in row.items():
                state = Z if mask >> i & 1 else bit
                for (answer, after), q in outcomes(state, fast_bit, rho, canonical).items():
                    assert answer == bit  # including reports of probability zero
                    target = mask | (int(after == Z) << i)
                    nxt[target] += p*q
            row = nxt
            prefix = 2*prefix + answer  # all branches returned the same bit
        # A clears the charge but preserves the conversion mask.
    assert sum(row.values()) == 1 and all(mask & pattern == pattern for mask in row)
    return dict(row)


def check_readers():
    rows = 0
    for policy in range(128):
        decoded = {}
        for word in range(8):
            # The fixed midpoint rule is admissible at both radii.
            fixed, = tour(policy, word, 0, Q(1), True)
            assert fixed not in decoded
            decoded[fixed] = word
            for rho in (Q(1), INTERIOR):
                assert tour(policy, word, 0, rho, True) == {fixed: 1}
                assert tour(policy, word, fixed, rho, True) == {fixed: 1}
                # Include states reachable only by exact boundary reports.
                first = tour(policy, word, 0, rho, False)
                assert fixed in first
                if rho == 1:
                    assert first[0] == 1
                else:
                    assert all(p > 0 for p in first.values())
                for mask in first:
                    row = tour(policy, word, mask, rho, False)
                    rows += 1
                    assert row.keys() <= first.keys()
                    # A finite monotone chain with these rows reaches fixed
                    # almost surely in the interior. At e0 every row stays put.
                    assert (row[mask] == 1) == (rho == 1 or mask == fixed)
        assert len(decoded) == 8
    print(f'Disclosure: 128 readers, 8 words, {rows} exact uniform tour rows')
    print('At 7e0/6 absorbing masks identify all words. At e0 all start masks persist almost surely.')


def check_concealment():
    """For one bit and B copies the same trace can be kept for B requests."""
    for budget in range(1, 6):
        copies = [[x]*budget for x in (X, Y)]
        for request in range(budget):
            for bit, blocks in enumerate(copies):
                for i, state in enumerate(blocks):
                    a, state = isolate(state, 0)
                    c, blocks[i] = isolate(state, 1)
                    if not (a and c):
                        assert a != c and int(a) == bit
                        break
                else:
                    raise AssertionError('No fresh copy')
                assert [j for j,s in enumerate(blocks) if s == Z] == list(range(request+1))
        assert copies[0] == copies[1] == [Z]*budget
    print('Concealed through t=B requests, B=1..5. Both final states are identical.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_scale()
    assert outcomes(X, X, Q(1), False) == {(X, X): 1, (X, Z): 0}
    assert outcomes(Y, X, Q(1), False) == {(Y, Y): 1}
    assert outcomes(X, X, INTERIOR, False)[X, Z] == Q(1, 7)
    check_readers()
    check_concealment()
