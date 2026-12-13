"""One real word, uniformly hidden. All arithmetic in the tests is exact."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import sqrt


def profiles(d):
    # Previous bit, quadratic parity, trit. Only d is public input to this routine.
    states = {(0,0,0):1}
    for a in d:
        new = defaultdict(int)
        for (prev,p,r),num in states.items():
            for b in (0,1):
                new[b,p^(prev*b),(r+a*b)%3] += num
        states = new
    flat,quad,signed = [0]*3,[0]*3,[0]*3
    for (_,p,r),num in states.items():
        flat[r] += num
        quad[(r+p)%3] += num
        signed[r] += (-1)**p*num
    return flat,quad,signed


def brute(d):
    res = [0]*3
    for w in product(range(2),repeat=len(d)):
        r = sum(a*b for a,b in zip(w,d))
        p = sum(a*b for a,b in zip(w,w[1:]))%2
        res[(r+p)%3] += 1
    return res


def norm(v):
    a,b,c = v
    return a*a+b*b+c*c-a*b-b*c-a*c


def test():
    print('n | plain advantage | quadratic advantage | quadratic * sqrt(K)')
    for n in range(1,10):
        K = 2**n
        missed_plain = missed_quad = power = 0
        for d in product(range(3),repeat=n):
            flat,quad,signed = profiles(d)
            if n<=6:
                assert brute(d) == quad
            assert norm(signed) <= 2*K
            assert sum(quad) == sum(flat) == K
            assert 0 <= min(quad) <= K-max(quad)
            power += norm(signed)
            missed_plain += min(flat)
            missed_quad += min(quad)
        assert power == 3**n*K
        plain = Fraction(1,3)-Fraction(missed_plain,K*3**n)
        quad = Fraction(1,3)-Fraction(missed_quad,K*3**n)
        assert plain == Fraction(2,3)**n/2
        assert (sqrt(3/8)-0.5)/3 <= quad*sqrt(K) <= sqrt(2/3)
        print(n,plain,quad,format(quad*sqrt(K),'.6f'),sep=' | ')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    test()
