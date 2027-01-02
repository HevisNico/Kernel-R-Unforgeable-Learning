"""Two-pass gradient, source deletion and multiclass checks.
Use Python 3.10+ and the standard library. Run python3 -I -B check.py.
Training, binomial probabilities and comparisons use rational arithmetic.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import defaultdict, Counter

if not __debug__:
    raise RuntimeError("Enable assertions.")

n = 6
F = list(product((-1, 1), repeat=n))
gamma = Q(19, 9)


def rows(f, removed):
    # The one-row design M = (1,...,1). Coordinates u,p_1,...,p_n,v.
    def sample(i, sign, u, p):
        x = [Q(0)]*(n+2)
        x[0], x[1+i] = sign*u, sign*p
        return tuple(x)

    def triple(i, s):
        return [sample(i, s, Q(0), Q(1)), sample(i, s, Q(2, 3), -Q(1, 3)),
                sample(i, s, -Q(1, 3), -Q(2, 3))]

    anchor = (Q(0),)*(n+1)+(Q(1),)
    left = [triple(i, x) for i, x in enumerate(f)]
    right = [triple(i, -x) for i, x in enumerate(f)]
    first = sum(left+right, [])+[anchor]*(12-removed)
    second = [anchor]*(6-removed)+sum([a+b for a, b in zip(left, right)], [])+[anchor]*6
    assert len(first) == len(second) == 6*n+12-removed
    assert Counter(first) == Counter(second)
    return [(3*n, first), (6, second)]


def fit(f, removed, eta):
    w = (Q(0),)*(n+2)
    log = []
    for width, stream in rows(f, removed):
        for start in range(0, len(stream), width):
            batch = stream[start:start+width]
            grad = [Q(0)]*len(w)
            loss = Q(0)
            for x in batch:
                err = sum(a*b for a, b in zip(w, x))-1
                loss += err**2/2
                for j, a in enumerate(x):
                    grad[j] += err*a
            g = tuple(a/len(batch) for a in grad)
            w = tuple(a-eta*b for a, b in zip(w, g))
            log.append((loss/len(batch), g, w))
    return w, tuple(log)


def training():
    for eta in [Q(1, 4), Q(3, 4)]:
        records, outcomes = defaultdict(set), set()
        margins = []
        for f in F:
            w, transcript = fit(f, 0, eta)
            v, _ = fit(f, 1, eta)
            records[sum(f)].add((w, transcript))
            assert w[1:-1] == (Q(0),)*n and v[0] == w[0]
            assert v[1:-1] == tuple(-gamma*(eta/6)**2*x for x in f)
            answer = []
            for i, x in enumerate(f):
                change = ((v[0]-w[0])/3 + v[i+1]-w[i+1]
                          + 4*gamma/5*(v[-1]-w[-1]))/2
                assert change == -gamma*(eta/6)**2*(x+4*(1-eta)**2)/2
                margins.append(abs(change))
                answer.append(int(change > 0)-int(change < 0))
            outcomes.add(tuple(answer))
        assert all(len(v) == 1 for v in records.values())
        assert len({next(iter(v))[0] for v in records.values()}) == n+1
        assert len(outcomes) == (64 if eta > Q(1, 2) else 1)
        if eta == Q(3, 4):
            assert min(margins) == Q(19, 1536)
        print(f"eta={eta}: {len(F)} fits and replays, {len(records)} distinct "
              f"records, distinct sign tables {len(outcomes)}, least margin {min(margins)}")



eps = Q(1, 6)
q = 1-eps
a, b = Q(2, 3), Q(3, 4)
half = Q(1, 2)


def sharp(x):
    return x*x/(x*x+(1-x)**2)


def step(x, y=0):
    return q*sharp(x)+eps*y


def init(r):
    return Q(3+r,6+r)


def binary():
    assert step(a) == a and step(b) == b
    assert init(2) < a == init(3) < init(4) < b
    for r, t in [(1, 2), (2, 5)]:
        x = init(r)
        for _ in range(t):
            assert x > half
            x = step(x)
        assert x < half
        print(f"Copies {r}, first loss {t}, score {float(x):.9f}")
    for r in [3, 4, 6, 12]:
        x = min(b, init(r))
        budget = q-a/sharp(x)
        assert (q-budget)*sharp(x) == a
        print(f"Copies {r}, starting score {init(r)}, extra correction infimum {budget}")
    assert q-a/sharp(init(4)) == Q(13,294)
    assert q-a/sharp(b) == Q(5,54)
    count = 0
    def potential(x):
        return max(0, q-a/sharp(min(x,b))) if x else Q(0)
    for i, j in product(range(80,121),range(101)):
        x, delta = Q(i,120), q*Q(j,100)
        assert potential(x) <= delta+potential((q-delta)*sharp(x))
        count += 1
    print("Rational budget comparisons", count)


def odds(ratios, y):
    den = 1 + sum(r*r for r in ratios)
    return sorted(((q*r*r+eps*den*c)/(q+eps*den*y[0])
                   for r, c in zip(ratios,y[1:])), reverse=True)


def multiclass():
    assert step(Q(3,5)) < Q(3,5) < a
    z = odds([Q(1,3),Q(1,3)], [0,1,0])
    assert z == [Q(16,45),Q(1,9)]
    v = odds([Q(2,5),Q(1,9)], [0,1,0])
    assert v[0] < Q(2,5) and v[1] < Q(1,9)
    print("Three-class first rival odds", *z, "box image", *v)
    count = 0
    grid = [[Q(j,6),Q(k,6)] for j in range(7) for k in range(j+1)]
    for x, y in product(grid,repeat=2):
        if x[0] > y[0] or sum(x) > sum(y):
            continue
        z = odds(y,[0,1,0])
        for i in range(5):
            for j in range(5-i):
                w = odds(x, [Q(i,4),Q(j,4),Q(4-i-j,4)])
                assert w[0] <= z[0] and sum(w) <= sum(z)
                count += 1
    print("Weak majorization comparisons",count)


def two_bits():
    # Order of the bins is (--), (-+), (+-), (++) for account and correction.
    def decode(v):
        assert 0 < v < 1 and (v <= 1-a or v >= a)
        return (int(v > half), int(eps < v < half or v >= q))

    def separated(v):
        cuts = (Q(5,24), half, Q(19,24))
        assert min(abs(v-c) for c in cuts) >= Q(1,24)
        return divmod(sum(v > c for c in cuts), 2)

    assert step(a,1) == q and step(1-a,0) == eps
    assert a+eps == q and q < 1
    # Interval endpoints after the first truthful step and invariance.
    intervals = {(1,0):(a,b), (1,1):(q,Q(1)), (0,0):(Q(0),eps), (0,1):(1-b,1-a)}
    for (z,y),(l,u) in intervals.items():
        assert separated(l) == separated(u) == (z,y)
        assert l <= step(l,y) <= step(u,y) <= u
        lo,hi = (a,b) if z else (1-b,1-a)
        assert l <= step(lo,y) <= step(hi,y) <= u
    count = 0
    for r,z,y in product(range(13),range(2),range(2)):
        x = init(r) if z else 1-init(r)
        for t in range(1,6):
            x = step(x,y)
            if r >= 3:
                assert decode(x) == (z,y)
                if r <= 6:
                    assert separated(x) == (z,y)
                count += 1
        assert x != half and int(x > half) == (z if r >= 3 else y)
    print("Two-bit decoding checks", count, "invariant intervals", len(intervals))
    # Arbitrary changing hard targets, including both equality cases.
    count = 0
    for r,z,ys in product((3,4,6,12),range(2),product(range(2),repeat=6)):
        x = init(r) if z else 1-init(r)
        for y in ys:
            x = step(x,y)
            assert decode(x) == (z,y)
            count += 1
    print("Two-bit checks with varying labels", count)


def histories():
    C = [f for f in F if sum(f) == 0]
    assert len(C) == 20
    # The worst allowed score at r=3 stays fixed in each preferred
    # orientation. Check every simultaneous hard external correction.
    total = 0
    for z, y in product(C,product((0,1),repeat=n)):
        x = [a if zi>0 else 1-a for zi in z]
        v = [step(xi,yi) for xi,yi in zip(x,y)]
        assert tuple(1 if p>half else -1 for p in v)==z
        assert all(max(p,1-p) >= a for p in v)
        total += 1
    print("Protected tables with hard correction vectors", total)
    trials = [(f,z) for f in C for z in C]
    genuine = Counter(f for f,z in trials)
    resampled = Counter(z for f,z in trials)
    inverted = Counter(tuple(-i for i in f) for f,z in trials)
    assert genuine == resampled == inverted
    assert sum(f==z for f,z in trials)==20
    print("Independent pairs",len(trials),"matching histories",sum(f==z for f,z in trials))
    # Exact survival through a finite horizon under constant corrections.
    width = 12
    dist = {a: Q(1)}
    for t in range(1,9):
        nxt = defaultdict(Q)
        for x,mass in dist.items():
            p = sharp(x)
            for k in range(width+1):
                y = q*k/width
                if y>half:
                    nxt[y] += mass*comb(width,k)*p**k*(1-p)**(width-k)
        dist = nxt
        if t in (1,4,8):
            print(f"Width {width}, copies 3, survival through {t}: {float(sum(dist.values())):.9f}")


if __name__ == "__main__":
    training()
    binary()
    multiclass()
    two_bits()
    histories()

