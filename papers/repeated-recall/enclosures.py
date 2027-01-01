#!/usr/bin/env python3
"""Compare the coarse training bounds with independent, tighter ones."""
import check as c
import timing as t


def inherited_pair(x):
    # Reproduce just the two former endpoints to make the regression observable.
    lo = c.en(c.b*x)[0] - c.en(c.a1*x)[1]
    hi = c.en(c.b*x)[1] - c.en(c.a0*x)[0]
    return c.a1 * lo / (c.a1-c.b), c.a0 * hi / (c.a0-c.b)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    x = t.F(1,2)
    lo, hi = t.h(x)
    a, b = inherited_pair(x)
    assert b < lo < hi < a
    print('Old interval at 1/2 is reversed. Corrected interval encloses the independent check.')
    # Check every pulse age actually evaluated by the training certificate.
    original = c.h
    ages = set()

    def checked_h(age):
        pair = original(age)
        lower, upper = t.h(age)
        assert pair[0] <= lower <= upper <= pair[1], age
        ages.add(age)
        return pair

    c.h = checked_h
    checked_h(x)
    c.main()
    print(f'Nested pulse intervals at {len(ages)} distinct ages including 1/2.')
