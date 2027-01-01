"""Arithmetic checks for circulation.md, Python 3.10+ and the standard library.

Run from this directory with python3 -I -B circulation.py. The bounds use
fractions and the outward enclosures in read_bounds.py via same_disk.py.
Manufactured Fourier modes test the normalization. This is not a flow solver.
"""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import permutations, product
from math import comb, prod
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

pr = SimpleNamespace(**run_path(str(Path(__file__).with_name("same_disk.py"))))
N, R, r = 8, Q(3), Q(9, 8)
PI = Q(22, 7)  # upper bound
LOW, HIGH = Q(341, 384), Q(143, 128)
ERR = Q(354, 1000)
WORDS = tuple(product((1, -1), repeat=4))


def angles():
    axes = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    observed = set()
    for a, b, spin in ((3, 1, 1), (3, 1, 3), (3, 0, 4)):
        assert Q(a*a + b*b, 10000) < Q(1, 4)**2
        for _ in range(4):
            v = [(a - spin*y, b + spin*x) for x, y in axes]
            dots = [x*u + y*w for (x, y), (u, w) in zip(v, v[1:] + v[:1])]
            assert min(map(abs, dots)) >= 2
            observed.add(tuple(1 if d > 0 else -1 for d in dots))
            a, b = -b, a
    allowed = {x for x in WORDS if x[0]+x[2] >= 0 and x[1]+x[3] >= 0}
    assert observed == allowed and len(observed) == 9
    for x in WORDS:
        orbit = {tuple(x[j]*h[j]*h[(j+1) % 4] for j in range(4)) for h in WORDS}
        assert orbit == {y for y in WORDS if prod(y) == prod(x)}
    print("Angles: 9 rigid-motion patterns, 2 parity classes under axis reversals.")


def cells():
    # Reuse the bounds for a single exposed cell, without the common volley.
    with redirect_stdout(StringIO()):
        pr.cell_bounds()
        pr.consultation()
    assert (pr.L*pr.h(1)).hi < Q(".9")
    assert Q(8)*(Q(".1") - Q(".025")) == Q(".6")
    assert 20 - 1 > 15 and (pr.Box(".9")*pr.E("-7.5")).hi < Q(".0005")
    assert pr.U.hi < 4*Q(".997") and pr.G.hi < 4*Q(".997")
    slow, fast = Q(".997"), Q("1.003")
    first = Q(".019") + Q("1.08")/fast
    last = Q(".021") + Q("1.08")/slow
    assert pr.E(pr.b.le*fast*(Q("1.210")-first)).hi < Q(1024, 355)
    assert pr.E(pr.b.le*slow*(Q("1.247")-last)).lo > Q(1024, 277)
    assert Q(1, 8) + Q("1.255")/4 < Q(1, 2)
    print("Cells: silent first pulses, guard and read windows, write inside (1.210, 1.247).")


def gate():
    a, b, eps, tol, gain = Q(7, 2), Q(31, 8), Q(1, 64), Q(1, 4), Q(1, 32)
    assert 3 + tol < Q(223, 64) == a-eps < b+eps == Q(249, 64) < 4
    assert (1-gain)*(b-a-2*eps)/(b-a) == LOW
    assert (1+gain)*(b-a+2*eps)/(b-a) == HIGH < Q(9, 8)
    count = 0
    for x, total in product(WORDS, (a-eps, a+eps, b-eps, b+eps)):
        for progress in set(permutations((1, 1, 1, total-3))):
            assert sum(progress) == total
            for error in WORDS:
                assert all(x[j]*(x[j]*progress[j] + tol*error[j]) > 0 for j in range(4))
                count += 1
    print(f"Gate: {count} vertex checks, signed dose in [{LOW}, {HIGH}].")


def source_and_energy():
    # Integral of (153/128) * (1-(2t-1)^8)^2 on [0,1].
    peak = Q(153, 128)
    assert peak*(1 - Q(2, 9) + Q(1, 17)) == 1
    assert Q(9, 8)*peak/(3**2 - Q(3, 2)**2) < Q(1, 5)
    assert pr.E(4).lo > 32
    assert Q(9, 120) < Q(7, 25)**2

    # Gradient energy of the translation trial field, divided by pi |V|^2.
    def primitive(s):
        return (-16/s**2 + s**2)/9

    assert primitive(Q(2)) - primitive(Q(1)) == Q(5, 3)
    assert 10*PI/3 + (Q(9, 8)+Q(1, 5)+32*Q(7, 25))**2 < 11**2
    assert 10*PI/3 + 4*Q(9, 8)**2/6 < 12
    print("Local force: support radius 3, pi times vorticity bound < 1/5, L2 speed < 11.")


def errors():
    q = (r/R)**(2*N)
    e = 1 + r**(-2*N)
    series = N*q/((1-q)**2*(1-R**(-4*N)))
    harmonic_sq = 4*PI*e**2*series
    assert 121*harmonic_sq < Q(".050")**2
    assert 12*harmonic_sq < Q(".016")**2
    # 2*pi*sqrt(2)*B <= 2*sqrt(2)/5. Square away sqrt(2).
    green_sq = 2*(Q(2, 5)*r*r*PI/4*((1+q)/N + e/(N-2)))**2
    assert green_sq < Q(".179")**2
    mean = (r*r-1)/5
    noise = 2*PI*r/100
    assert mean == Q(17, 320) and noise < Q(".071")
    assert mean + noise + Q(".050") + Q(".179") < ERR
    assert Q(".016") + noise < Q(".087")
    assert ERR < Q(".5") < Q(".534") < LOW-ERR
    print("Eight probes: total error < 0.354 with local forcing, < 0.087 without taper.")
    print("With a correct word: first disk > 0.534, other disk < 0.354, cutoff 0.5.")


def green_modes():
    # Solve -Delta_n f = (n^2-4) with zero Dirichlet data in two ways.
    # First, f(s)=s^2-a*s^n-b*s^(-n). Second, integrate the Green derivative.
    def moment(p, x, y):
        return (y**(p+2) - x**(p+2))/(p+2)

    for n in (1, 3, 7, 8, 16, 24):
        a = (R**2-R**(-n))/(R**n-R**(-n))
        b = 1-a
        expected = 2*r**2 - n*(a*r**n-b*r**(-n))
        ratio = R**(-2*n)
        left = moment(n, Q(1), r) - moment(-n, Q(1), r)
        right = moment(-n, r, R) - ratio*moment(n, r, R)
        derivative = ((r**n+r**(-n))*right - (r**(-n)+ratio*r**n)*left)/(2*(1-ratio))
        assert (n*n-4)*derivative == expected
        # The derivative has a jump of -1 in r*d/dr.
        above = (1+r**(-2*n))*(1-(r/R)**(2*n))/(2*(1-ratio))
        below = -(1+(r/R)**(2*n))*(1-r**(-2*n))/(2*(1-ratio))
        assert above - below == 1
        if n % N == 0:
            assert above <= (1+r**(-2*N))/2
            assert -below <= (1+(r/R)**(2*N))/2
    print("Green function: 6 exact radial derivatives and diagonal jumps.")


def logic():
    count = 0
    for x, y, original, error in product(WORDS, WORDS, (True, False), (-ERR, ERR)):
        for score in ((LOW, HIGH) if original else (Q(-1, 5), Q(0))):
            reading = prod(x)*score + error
            accept = (x == y and prod(y)*reading > Q(1, 2))
            assert accept == (original and x == y)
            count += 1
    # Bit flags mean a lower bound U on an outer port or G at the centre.
    for x, y, a, b, c in product(range(2), repeat=5):
        raised = [a, b, c]
        raised[x] = 1
        if not raised[2] and not raised[1-y]:
            assert x == y
            raised[2] = 1  # compelled by a positive vote, via the guard lemma
            assert all(raised[2] or raised[1-z] for z in range(2))
    print(f"Decision: {count} interval endpoints and 32 monotone gain cases.")


def surface():
    def ramp(t):
        return 2772*sum((-1)**k*comb(5, k)*t**(k+6)/(k+6) for k in range(6))

    def profile(s):
        if s < Q(1, 9):
            return ramp(9*s)
        if s <= Q(4, 9):
            return Q(1)
        return ramp(9*(1-s)/5)

    assert ramp(Q(0)) == 0 and ramp(Q(1)) == 1
    # Push forward s = radius squared by s/(p+(1-p)s), then integrate
    # on the deformed rings. These reparametrizations are not Euler runs.
    for p in (Q(1, 8), Q(1, 2), Q(1), Q(2), Q(8), Q(32)):
        nodes = [Q(i, 90) for i in range(91)]
        images = [s/(p+(1-p)*s) for s in nodes]
        assert all(a < b for a, b in zip(images, images[1:]))
        values = [profile(p*t/(1+(p-1)*t))/2 for t in images]
        flux = [b-a for a, b in zip(values, values[1:])]
        assert sum(flux) == 0 and sum(map(abs, flux)) == 1
    total_error = Q(1, 8) + Q(3, 20)
    for c, scale, err in product(range(3), (LOW, HIGH), (-total_error, total_error)):
        m = c*scale + err
        assert int(m > Q(1, 2)) + int(m > Q(3, 2)) == c
    assert 2*LOW-total_error-Q(3, 2) == Q(1, 960)
    print("3D: 6 surface reparametrizations, zero signed flux, unit total variation.")
    print("3D: smallest threshold margin 1/960 including the extra forcing budget.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    angles()
    cells()
    gate()
    source_and_energy()
    errors()
    green_modes()
    logic()
    surface()
