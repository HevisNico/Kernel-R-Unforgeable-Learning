"""Reproduce turn-memory.md with Python 3.10+ and the local interval library.

The threshold checks use fractions. The decoder uses integer predicates on
fixed-point vectors. Two illustrative data generators use sin and cos.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import cos, sin, pi
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

origin = SimpleNamespace(**run_path(str(Path(__file__).with_name("first_origin.py"))))
N = 128
SCALE = 1000000


def atan_bounds(x):
    assert 0 < x < 1
    lo = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(12))
    return lo, lo + x**25/25


def thresholds():
    # Machin's identity, alternating series and rational tangent estimates.
    al, ah = atan_bounds(Q(1, 5))
    bl, bh = atan_bounds(Q(1, 239))
    lo, hi = Q("3.14159"), Q(22, 7)
    assert lo < 16*al-4*bh < 16*ah-4*bl < hi
    assert (1-Q(".72"))*Q(".72") > Q(".2")
    assert 1-Q(".8")**2/2+Q(".8")**4/24 < Q(".72")
    c = Q(7, 8)
    assert 4*c*c-c-2 > 0
    assert Q(".5")**2/2-7*Q(".5")**4/24 > Q(".1")
    assert hi/32 < Q(".1")
    r, root = Q(".60"), Q(".844")
    assert root**3 > r
    assert (1-r*r)**2/4+2*(r*r/2+Q(".25")-3*r*root/4) > Q(".2")
    for g, delta, eps in [(33, Q(".004"), Q(".001")), (32, Q(".034"), Q(".01"))]:
        bound = sum(lo**2/(2*k)-7*hi**4/(24*k**3)-delta*hi/k for k in (g, N-g))
        assert bound > Q(".20014" if g == 33 else ".20026")
        assert r*(delta/2-(delta/2)**3/6) > eps
    assert hi**2/2*(Q(1,34)+Q(1,94)) < Q(".198")
    # Exact energy comparison for the two renewal steps.
    r = Q(".999")
    t = 2*lo/N
    w = t**2/2-t**4/24  # lower bound for 1-cos(2*pi/N)
    assert (128-120*r*r-8*r)*w > 4*(1-r)**2+31*(1-r*r)**2
    assert 8*r*(1-r)*w+4*(1-r)**2 > (1-r*r)**2
    print("Gaps <= 33: error 0.001. Gaps <= 32: error 0.01. Gap 34 example E < 0.198.")


def three_queries():
    # Relative to query zero. Phases measured in units of pi.
    count = 0
    for y, z in product(range(N), repeat=2):
        if 34 <= y <= 94:
            # Put the variable half-turn on an arc with no query in its interior.
            start, end = (y, N) if z <= y else (0, y)
            answer = Q(1)
        else:
            lo, hi = (y, N) if y < 34 else (0, y)
            start = z if lo < z < lo+34 else lo
            end = start+34
            assert end <= hi
            answer = Q(y if y < 34 else y-N, 94) % 2
        k = end-start
        assert 34 <= k <= 94
        assert not any(start < i < end for i in (0, y, z))

        def phase(i, sign):
            inside = max(0, min(i, end)-start)
            return Q(i-inside, N-k) + sign*Q(inside, k)

        assert phase(N, 1) == 2 and phase(N, -1) == 0
        assert all(phase(i, 1) % 2 == phase(i, -1) % 2 for i in (0, y, z))
        assert phase(y, 1) % 2 == answer
        count += 1
    print(f"Three adaptive queries: {count} choices checked, identical answers for turns 0 and 1.")


def offsets(count):
    return [i for i in range(N) if (i+1)*count//N > i*count//N]


def coverage(sites):
    sites = set(sites)
    return min(sum((i+j) % N in sites for j in range(33)) for i in range(N))


def degree(polygon):
    # Half-open upward crossing of the positive horizontal ray. One vote
    # only, invalid input counts as an abstention rather than a new vote.
    winding = 0
    for (x, y), (a, b) in zip(polygon, polygon[1:]+polygon[:1]):
        det = x*b-y*a
        if not det and x*a+y*b <= 0:
            return None
        if y <= 0 < b and det > 0:
            winding += 1
        if b <= 0 < y and det < 0:
            winding -= 1
    return winding if abs(winding) <= 1 else None


def majority(votes):
    for value, n in Counter(votes).items():
        if value is not None and 2*n > len(votes):
            return value
    return None


def decode(reports, bad):
    """Integer coordinates, common scale. Requires the energy and error bounds."""
    sites = sorted(reports)
    q = 2*bad+1
    if bad < 0 or any(i < 0 or i >= N for i in sites) or coverage(sites) < q:
        return None
    outer = []
    for i, root in enumerate(sites):
        rest = sites[i+1:]+sites[:i]
        inner = []
        for j in range(q):
            polygon = [reports[root]]+[reports[t] for t in rest[j::q]]
            inner.append(degree(polygon))
        outer.append(majority(inner))
    return majority(outer)


def sample(i, m, radius=1):
    angle = 2*pi*i*m/N
    return tuple(round(SCALE*radius*x) for x in (cos(angle), sin(angle)))


def test_sampling():
    cases = 0
    for b in range(17):
        q = 2*b+1
        size = (N*q+32)//33
        sites = offsets(size)
        assert coverage(sites) == q and coverage(offsets(size-1)) < q
        for i, root in enumerate(sites):
            rest = sites[i+1:]+sites[:i]
            chains = [[root]+rest[j::q] for j in range(q)]
            assert sorted(x for chain in chains for x in chain[1:]) == sorted(rest)
            for chain in chains:
                gaps = [(v-u) % N for u, v in zip(chain, chain[1:]+[root])]
                assert sum(gaps) == N and max(gaps) <= 33
        # All error locations for b<=2, plus deterministic examples above.
        if b <= 2:
            masks = list(combinations(sites, b))
        else:
            masks = [sites[:b], sites[-b:], sites[::3][:b]]
        for m, mask in product((-1, 0, 1), masks):
            measured = {}
            for i in sites:
                x, y = sample(i, m)
                measured[i] = x+900*(-1)**i, y
            for pos, index in enumerate(mask):
                measured[index] = (0, 0) if pos % 2 else sample(index, -m or 1)
            assert decode(measured, b) == m
            cases += 1
    # One layout with two flagged erasures and one arbitrarily bad value.
    sites = offsets(20)
    for erased in combinations(sites, 2):
        data = {i: sample(i, 1) for i in sites if i not in erased}
        data[min(data)] = (0, 0)
        assert decode(data, 1) == 1
    print("20 probes: 190 pairs of flagged erasures with one further bad value.")
    assert coverage(range(N)) == 33 and decode({i: (1, 1) for i in range(N)}, 17) is None
    print(f"Minimum layouts for b=0..16 checked. {cases} numerical examples decoded.")


def test_renewal():
    # Each step knows the ordered positions and only the four surviving vectors.
    def energy(u):
        return sum(abs(x-y)**2/2+(1-abs(x)**2)**2/4 for x, y in zip(u, u[1:]+u[:1]))

    for m in (-1, 0, 1):
        field = [complex(*sample(i, m))/SCALE for i in range(N)]
        original = set(range(N))
        for shift in (0, 16):
            keep = set(range(shift, N, 32))
            observations = {i: (round(field[i].real*SCALE), round(field[i].imag*SCALE))
                            for i in keep}
            turn = decode(observations, 0)
            assert turn == m
            # Refill the arcs using the common orientation of the retained sites.
            start = field[shift]/abs(field[shift])
            radius = .999 if turn else 1
            new = [field[i] if i in keep else
                   start*radius*complex(*sample(i-shift, turn))/SCALE for i in range(N)]
            assert energy(new) <= energy(field)+1e-10
            if m:
                assert energy(new) < energy(field)
            field = new
            original &= keep
        assert not original
        assert decode({i: (round(z.real*SCALE), round(z.imag*SCALE))
                       for i, z in enumerate(field)}, 16) == m
    print("Two numerical 124-site renewals: no original sites, all three turns preserved.")


def square_labels():
    # A bit is 1 exactly when the corresponding velocity product is negative.
    opposite = {(0, 0): 0, (1, 0): 1, (0, 1): 2}
    labels = {w: opposite[w[0], w[2]] + 3*opposite[w[1], w[3]] for w in origin.WORDS
              if w[::2] in opposite and w[1::2] in opposite}
    assert sorted(labels.values()) == list(range(9))
    observed = set()
    for x, y, spin in [(3, 1, 1), (3, 1, 3), (3, 0, 4)]:
        for _ in range(4):
            vectors = [(x, y+spin), (x-spin, y), (x, y-spin), (x+spin, y)]
            dots = [u*a+v*b for (u, v), (a, b) in zip(vectors, vectors[1:]+vectors[:1])]
            assert all(dots)
            for i in range(2):
                assert dots[i]+dots[i+2] == 2*(x*x+y*y)
            observed.add(tuple(int(v < 0) for v in dots))
            x, y = -y, x
    assert observed == set(labels)
    return labels


def code(value):
    assert 1 <= value <= 80
    return tuple((0, 1, -1)[(value//(3**r)) % 3] for r in range(4))


def check_table(name, labels):
    width = len(set(labels.values()))
    assert set(labels.values()) == set(range(width))
    n = 80//width
    states = {(rank, w): code(1+width*rank+labels[w])
              for rank in range(n) for w in labels}
    zero = (0,)*4
    assert len(set(states.values()) | {zero}) == n*width+1 <= 81 < (n+1)*width+1
    for (rank, w), state in states.items():
        value = sum((0, 1, -1).index(t)*3**i for i, t in enumerate(state))
        assert divmod(value-1, width) == (rank, labels[w])

    def selected(rails):
        halves = [set(), set()]
        for h in range(2):
            for rank in range(n):
                for a, b in product((0, 1), repeat=2):
                    if rails[2*h] == (rank, a) and rails[2*h+1] == (rank, b):
                        halves[h].add((rank, (a, b)))
        return [states[k, x+y] for k, x in halves[0] for m, y in halves[1]
                if k == m and x+y in labels]

    # Every word in the sensor alphabet, every rank and every single missing
    # or inconsistent view for the two tables which store the signs.
    faults = 0
    if width > 1:
        for rank, w in product(range(n), origin.WORDS):
            rails = [(rank, bit) for bit in w]
            assert selected(rails) == ([states[rank, w]] if w in labels else [])
            for j in range(4):
                for replacement in [None]+[(k, w[j]) for k in range(n) if k != rank]:
                    assert not selected(rails[:j]+[replacement]+rails[j+1:])
                    faults += 1
        print(f"{name}: {faults} missing or inconsistent single-view examples select no code.")
    # Compare one representative per stored value, including equal words
    # at distinct ranks. The rank-only table was checked above on every word.
    reps = {state: key for key, state in states.items()}
    hits = 0
    for a, b in product(reps, repeat=2):
        witness = tuple(-x for x in b)
        equal = all(x+y == 0 for x, y in zip(a, witness))
        assert equal == (reps[a] == reps[b])
        hits += equal
    assert hits == n*width
    print(f"{name}: {n} ranks, {len(reps)**2} surface pairs, {hits} matches.")


def batch():
    check_table("Rigid square", square_labels())
    check_table("All four-bit words", {w: i for i, w in enumerate(origin.WORDS)})
    check_table("Rank only", {w: 0 for w in origin.WORDS})


def gates():
    o = origin
    assert (o.birth*o.h(".666573")).hi < o.FIRE < (o.birth*o.h(".666574")).lo
    assert Q(".666573")+Q("1.33343") >= 2
    assert 80*(Q(".666574")+Q("1.33346")-2) < Q(".003")
    print("Hop delays [1.33343,1.33346] verified through 80 ranks.")
    assert (o.C*o.h(1)).hi < Q(".670")
    assert o.G.hi < Q("2.187") < 4*Q(".997")
    assert ((o.C+o.L)*o.h(1)).hi < o.FIRE
    assert (o.birth*o.h(".666")).hi < o.FIRE < (o.birth*o.h(".667")).lo
    # Ages are relative to the path schedule offset S.
    lo, hi = Q(".666"), Q(".670")
    for _ in range(2):
        assert hi-lo+Q(".667") < 1 and hi-lo+1 < Q("1.095")
        lo, hi = lo+1+Q(".666"), hi+1+Q(".667")
    assert (lo, hi) == (Q("3.998"), Q("4.004"))
    assert hi+1+o.DONE == Q("6.259") < 16
    assert (o.C*o.h(1)*o.exp(-(16-hi-2)/2)).hi < Q(".00453")
    assert (o.G*o.h(".46")).lo > o.FIRE
    assert 16+o.DONE < 163
    print("Two gate layers: (3.998,4.004) after S. Write complete before S+6.259.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    thresholds()
    three_queries()
    test_sampling()
    test_renewal()
    batch()
    gates()
