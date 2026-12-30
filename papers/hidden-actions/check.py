#!/usr/bin/env python3
"""Rational endpoint checks for the six-cell experiment. Standard library only."""
import math
from collections import Counter
from fractions import Fraction as F

# a = log 4. Bound the positive tail of 4 atanh(1/3).
p = F(1, 3)
a0 = 4 * sum(p**j / j for j in range(1, 32, 2))
a1 = a0 + 4 * p**33 / (33 * (1 - p*p))
b = F(1, 2)
target = F('.9')
eps = F('0.000001')  # upper bound for excess main charge at a slot boundary


def en(x):
    """Enclose exp(-x) on [0,2]. Tail terms decrease from order 2."""
    assert 0 <= x <= 2
    s = sum((-x)**i / math.factorial(i) for i in range(22))
    return s, s + x**22 / math.factorial(22)


def h(t):
    assert 0 < t <= 1
    # Subtract the largest possible exponential for the lower bound.
    # The prefactor decreases with alpha, while the difference increases.
    lower = en(b*t)[0] - en(a0*t)[1]
    upper = en(b*t)[1] - en(a1*t)[0]
    assert lower > 0
    lo, hi = a1 * lower / (a1-b), a0 * upper / (a0-b)
    assert lo <= hi
    return lo, hi


def check_half_age():
    # At t=1/2, exp(-log(4)*t) is exactly 1/2. Bypass that term entirely.
    half = F(1, 2)
    left, right = en(b * half)
    lo, hi = h(half)
    assert lo <= a1 * (left - half) / (a1 - b)
    assert a0 * (right - half) / (a0 - b) <= hi


def gain(n, jitter):
    x = F('.6') * n
    lower = 1 / en(x-jitter)[1] if x >= jitter else en(jitter-x)[0]
    return F('.3') * lower, F('.3') / en(x+jitter)[0]


def crosses(terms, lo, hi, residue=eps):
    """Bound a threshold time given (gain interval, arrival interval) pairs."""
    lo, hi = F(lo), F(hi)
    assert all(F('.04') < lo - v and hi - u < 1 for _, (u, v) in terms)
    assert residue + sum(g[1]*h(lo-u)[1] for g, (u, v) in terms) < target
    assert sum(g[0]*h(hi-v)[0] for g, (u, v) in terms) > target
    return lo, hi


def certificate(jitter, narrow=False):
    G = [gain(i, jitter) for i in range(4)]
    assert G[-1][1] < 4
    origin = (F(0), F(0))
    single = crosses([(G[3], origin)], '.648', '.659')
    double = crosses([(G[3], origin)]*2, '.218', '.221')
    crosses([(G[i], origin) for i in (0, 3)], '.475', '.482')
    for u, v in (single, double):
        crosses([(G[i], (u, v)) for i in (2, 3)], u+F('.306'), v+F('.310'))
    # Silent pairs arrive within .011, so all pulses expire before any write.
    assert eps + (G[2][1]+G[1][1])*h(F(1))[1] < target
    assert G[3][0]*h(F(1))[0] > target
    if narrow:
        single = crosses([(G[3], origin)], '.65318033', '.65318034', 0)
        double = crosses([(G[3], origin)]*2, '.21968710', '.21968711', 0)
        # After destructive queries the output can have two strong gains.
        # A silent slot may have left eps excess charge in this cell.
        for u, v in (single, double):
            crosses([(G[3], (u, v))]*2, u+F('.219'), v+F('.221'))
            crosses([(G[3], (u, v))], u+F('.648'), v+F('.659'))
            crosses([(G[i], (u, v)) for i in (2, 3)], u+F('.306'), v+F('.310'))
        crosses([(G[3], double), (G[3], single)], '.703', '.706')
        for i, lo, hi in [(3, '.729', '.732'), (2, '.849', '.852')]:
            crosses([(G[i], double), (G[5-i], single)], lo, hi)
        print('Nominal arbitrary masks | isolated and paired outputs, including (H,H)')
        bounds = [('1.73053956', '1.73053960'), ('1.85079150', '1.85079154')]
    else:
        bounds = [('1.724', '1.737'), ('1.844', '1.858')]
    times = []
    for i, (low, high) in zip((3, 2), bounds):
        terms = [(G[i], (1+double[0], 1+double[1])),
                 (G[5-i], (1+single[0], 1+single[1]))]
        times.append(crosses(terms, low, high, 0))
    assert times[1][0] - times[0][1] >= F('.107')
    print('log-gain radius %s | strong early (%s, %s) | weak early (%s, %s)' %
          (jitter, *bounds[0], *bounds[1]))


def train(word):
    # The crossing checks above justify these dose and firing decisions.
    g = [[0, 0] for _ in range(3)]

    def step(v, mask):
        active = [g[v][j] for j in mask]
        if 3 in active:
            assert sorted(active) in ([3], [0, 3], [2, 3], [3, 3])
            return True
        assert sum(active) <= 3 and all(i <= 2 for i in active)
        for j in mask:
            g[v][j] += 1
        return False

    patterns = dict(A='ac', B='ad', C='bc', D='bd', E='abcd')
    for letter in word:
        fired = [step(i, [j for j, c in enumerate(pair) if c in patterns[letter]])
                 for i, pair in enumerate(('ab', 'cd'))]
        active = [i for i in (0, 1) if fired[i]]
        if len(active) == 2:
            assert letter != 'E'
        step(2, active)
    assert g[:2] == [[3, 3], [3, 3]]
    return g[2]


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    check_half_age()
    assert a0*a0/4 > b*b and a0/4 > b*en(b)[1]
    assert F('.9')*en(F('1.45'))[1]**10 < eps
    assert F('.975')/h(F('.02'))[0] < 36
    # exp(.92) > 2.5. Protection lasts between 12 and 12.5.
    assert en(F('.92'))[1] < F('.4') < en(F('.88'))[0]
    # L_MARK < 12, L_SILENT < 2, L_ERROR < 10.
    assert en(F('.24'))[1] < F('.8')
    assert en(F('1.06'))[1]**2 < F('.125') and a1 < F('1.5')
    assert (3*4 + 3*36 + 1)*a1 + F('1.1') + F('4.5')*12 + F('2.4')*10 < 500
    assert Counter('AABEACCDB') == Counter('AACEABBDC')
    assert train('AABEACCDB') == [2, 3] and train('AACEABBDC') == [3, 2]
    print('Rational checks | auxiliary, energy and slot bounds | R doses (2,3) / (3,2)')
    certificate(F(0), narrow=True)
    certificate(F('.003'))


if __name__ == '__main__':
    main()
