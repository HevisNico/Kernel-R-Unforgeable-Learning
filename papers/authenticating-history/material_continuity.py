"""Exact checks for material-continuity.md, Python 3.10+ standard library."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

HERE = Path(__file__).parent
N = 128
PI_LO, PI_HI = Q("3.141592"), Q("3.141593")
B = Q(".197")


def bounds():
    turn = SimpleNamespace(**run_path(str(HERE / "turn_memory.py")))
    a, b = turn.atan_bounds(Q(1, 5))
    c, d = turn.atan_bounds(Q(1, 239))
    assert PI_LO < 16*a-4*d < 16*b-4*c < PI_HI
    native = SimpleNamespace(**run_path(str(HERE / "read_bounds.py")))
    assert (Q("1.5")*Q("1.003")*native.lm).hi < Q("16.79")
    t = 2*PI_HI/N
    fresh = N*(t**2/2-t**4/24+t**6/720)
    assert fresh+Q(".01")*Q("16.79")*Q("1.02")/4 < Q(".196997") < B

    def psi_lower(x):
        return x*x/2-7*x**4/24

    # Step 1 in the sampling note bounds each absolute angle by 0.8.
    # Convexity through 0.5 and tangent bounds thereafter.
    assert 4*Q(7, 8)**2-Q(7, 8)-2 > 0
    assert (PI_HI/24)*Q(".7") < Q(".10") < psi_lower(Q(".5"))
    assert (PI_HI/24)*Q(".8") < Q(".11") < psi_lower(Q(".7"))
    assert N*psi_lower(PI_LO/64) > Q(".15399") > B/2
    assert 48*psi_lower(PI_LO/24) > Q(".407") > 2*B
    assert 1-Q(7, 2)*Q(".5")**2 > 0
    v = Q(".066")
    assert v*(1-7*v**2/6) > Q(".065")
    assert Q("1.006")*(1-7*v**2/6) > 1
    assert Q(7, 24)*Q("1.006")**4 < Q(".30")
    assert Q(".8")*Q(".065") < Q(".10")
    print("Aggregate energy < 0.196997. Nonzero turn costs > 0.15399.")
    print("A nonzero change on <= 24 redirected targets would cost > 0.407 across both states.")


def cost(slope):
    assert abs(slope) <= Q(".065")
    return slope**2/2+Q(".30")*slope**4


def overlap():
    # k, excluded W, 10^5 x, 10^5 y, certified lower bound.
    rows = [(10, 72, 3142,   0, ".19702"),
            ( 2, 82, 3143, 688, ".19707"),
            ( 3, 77, 3152, 349, ".197"),
            ( 4, 75, 3156, 234, ".197"),
            ( 5, 74, 3157, 176, ".197"),
            ( 6, 74, 3148, 139, ".197"),
            ( 7, 73, 3158, 117, ".197"),
            ( 8, 73, 3153, 100, ".197"),
            ( 9, 73, 3150,  87, ".197"),
            (10, 73, 3147,  77, ".19736")]
    links = []
    for k, t, u, v, bound in rows:
        x, y = Q(u, 100000), Q(v, 100000)
        assert 0 <= y < x <= Q(".0325")
        assert cost(2*x)+cost(2*y) > 2*cost(x-y)
        loss = t*cost(2*x)+2*(N-t)*cost(x-y)+(N*(k-1)-(N-t))*cost(2*y)
        assert 4*PI_LO*x-loss > Q(bound) >= B
        if not y:
            assert t > k
            continue
        # W=H+(o+p)/2>t and o,p<=k imply H>=t-k+1.
        links.append(t-k+1)
    assert links == [81, 75, 72, 70, 69, 67, 66, 65, 64]
    assert all(n+1 > N//2 for n in links)
    print("Cuts per ring 2..10. Common links at least", *links)
    print("Common sites at least", *(n+1 for n in links))


def edges(ring):
    return dict(zip(ring, ring[1:]+ring[:1]))


def winding(phases):
    # Signed principal increments in units of pi.
    increments = [(b-a+1) % 2-1 for a, b in zip(phases, phases[1:]+phases[:1])]
    assert all(abs(d)*PI_HI < Q(".8") for d in increments)
    total = sum(increments)/2
    assert total.denominator == 1
    return int(total)


def exchange(left, right, start, count):
    """Check the graph surgery independently of the vectors."""
    assert len(left) == len(right) == N
    assert len(set(left+right)) == 2*N
    end = start+count
    assert 0 <= start < end <= N and count < N
    after = (left[:start]+right[start:end]+left[end:],
             right[:start]+left[start:end]+right[end:])
    old, new = edges(left) | edges(right), edges(after[0]) | edges(after[1])
    assert old.keys() == new.keys() == set(new.values())
    changed = {i for i in old if old[i] != new[i]}
    for ring in (left, right, *after):
        assert len(changed.intersection(ring)) == 2
    target = {old[i]: new[i] for i in changed}
    assert len(target) == 4 and all(target[target[t]] == t for t in target)
    assert len(set(left).intersection(after[0])) == N-count
    assert len(edges(left).items() & edges(after[0]).items()) == N-count-1
    return after


def sharpness():
    assert PI_HI**2*(Q(1, N)+Q(1, 83)) < Q(".19602") < B
    a = Q(1, N)
    phase = {}
    for ring, sign in [(0, 1), (1, -1)]:
        path = [a*i+sign*Q(max(0, i-45), 83) for i in range(N+1)]
        assert path[N] == 1+sign
        phase.update({(ring, i): v for i, v in enumerate(path[:N])})
    left, right = [[(r, i) for i in range(N)] for r in range(2)]
    out = exchange(left, right, 0, 46)
    for old, new, m in zip((left, right), out, (1, 0)):
        old_angle = [phase[v] for v in old]
        assert old_angle == [phase[v] for v in new]
        assert winding(old_angle) == m
    witness = {(r, i): -phase[1-r, i] for r in range(2) for i in range(N)}
    for old, new, m in zip((left, right), out, (0, -1)):
        assert [witness[v] for v in old] == [witness[v] for v in new]
        assert winding([witness[v] for v in new]) == m
        assert len(set(old).intersection(new)) == 82
    print("Exchange of 46 sites: 82 inherited sites, 81 links, turns (1,0) and (0,-1), energy < 0.19602.")


def drive():
    # Nominal auxiliary and main-unit schedule from the reference cell.
    r = SimpleNamespace(**run_path(str(HERE / "read_bounds.py")))
    assert (Q("1.8")*r.h(".666")).hi < Q(".9") < (Q("1.8")*r.h(".667")).lo
    cycle = 2*Q(".02")+Q("1.06")+Q(".15")
    second = Q("1.251")
    assert cycle == Q("1.25") < second
    assert second+Q(".02") == Q("1.271")
    assert second+Q(".04") == Q("1.291") < Q(".666")+1
    assert (Q("1.5")*Q(".8")*r.lm).lo > 13
    assert Q(".08")+3*Q(".1") == Q(".38") < Q("1.1")
    sensor_gain = r.Box(".975")/r.h(".02")
    work = (13+3*sensor_gain)*r.a+Q("1.1")+Q("4.5")*r.lm+Q("2.4")*r.le
    assert work.hi < 241
    assert N*(2*PI_HI/N)**4 < Q(".028")**2
    assert 2*Q(".028")/13 < Q(".005") < Q(".1")
    dates = [Q("1.275")+Q(".01")*(j+1)/129 for j in range(N)]
    assert Q("1.271") < Q("1.275") < dates[0] < dates[-1] < Q("1.285") < Q("1.291")
    assert all(t-s == Q(".01")/129 for s, t in zip(dates, dates[1:]))
    print("128 distinct dates inside protected MARK. Each active profile has norm < 0.005.")


def replacement():
    # All four signs positive. Four object fields are identical, all witness
    # fields on these rings are zero-phase constants throughout.
    marked = [(-1, i) for i in range(N)]
    blanks = [[(j, i) for i in range(N)] for j in range(N)]
    original = set(marked)

    def phase(v):
        j, i = v
        return Q(2*(i if j == -1 else j), N)

    angles = list(map(phase, marked))
    assert winding(angles) == 1
    for j in range(N):
        marked, blanks[j] = exchange(marked, blanks[j], j, 1)
        assert list(map(phase, marked)) == angles
        assert {phase(v) for v in blanks[j]} == {angles[j]}
        assert winding(list(map(phase, blanks[j]))) == 0
        assert len(set(marked) & original) == N-1-j
    assert winding(list(map(phase, marked))) == 1
    assert len(set(marked).union(*blanks)) == (N+1)*N
    print("128 one-site exchanges: zero original sites left, same four positive turns.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    bounds()
    overlap()
    sharpness()
    drive()
    replacement()
