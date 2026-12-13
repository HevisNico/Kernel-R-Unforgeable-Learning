"""Exact number of clauses with b auxiliary bits for the request interface."""
from itertools import product


def optimum(k, d, b):
    if k < 1 or d < 3 or b < 0:
        raise ValueError('Require k >= 1, d >= 3, b >= 0')
    t = min(k, 1 << min(k.bit_length(), b))
    a, r = divmod(k, t)
    return (t-r) * d**a + r * d**(a+1)


def encoding(k, d, b, width=1):
    """Positive row flags or disjunctions of width raw bits, then auxiliary bits."""
    optimum(k, d, b)
    if width < 1:
        raise ValueError('Need nonempty rows')
    t = min(k, 1 << min(k.bit_length(), b))
    # Split the shortest prefix. Unused suffix bits do not affect a leaf.
    codes = [()]
    while len(codes) < t:
        prefix = codes.pop(0)
        codes.extend([prefix + (v,) for v in (0, 1)])
    offset = k*d*width
    for j, code in enumerate(codes):
        guard = tuple((offset+i+1) * (1-2*v) for i, v in enumerate(code))
        groups = range(j, k, t)
        for indices in product(range(d), repeat=len(groups)):
            options = tuple((g*d+r)*width+x+1 for g, r in zip(groups, indices)
                            for x in range(width))
            yield guard + options


def check():
    count = 0
    for k, d, width in [(1, 3, 2), (2, 3, 1), (2, 4, 1), (3, 3, 1), (4, 3, 1)]:
        n = k*d*width
        for b in range(4):
            actual = list(encoding(k, d, b, width))
            assert len(actual) == optimum(k, d, b)
            for x in product((0, 1), repeat=n):
                expected = any(all(any(x[(i*d+r)*width:(i*d+r+1)*width])
                                   for r in range(d)) for i in range(k))

                def passed(w):
                    return all(any(w[abs(l)-1] == (l > 0) for l in c)
                               for c in actual)

                assert expected == any(passed(x + y) for y in product((0, 1), repeat=b))
                count += 1
    print('Projected truth values checked', count)
    print('32 groups of three rows, bits 0 through 5',
          [optimum(32, 3, b) for b in range(6)])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    check()
