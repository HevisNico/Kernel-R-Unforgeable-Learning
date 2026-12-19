"""Finite diagnostics for Time's arrow at half the frame rate.

Only Python (3.10 or later) and NumPy are required. No random trials.
Use OPENBLAS_NUM_THREADS=1 python3 -W error check.py
The diagnostics are not a proof of the limits or of the uniform bounds.
"""
from fractions import Fraction as F
from math import comb, factorial, log2
import numpy as np


def require(q):
    if not q:
        raise AssertionError("diagnostic failed")


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-12, rtol=2e-11)


def h(p):
    return -p * log2(p) - (1-p)*log2(1-p)


def gamma(p):
    return (0.5-p)*log2((1-p)/p)


def kappa(p):
    r = 1-2*p
    return 2*r/(1+r*r)


def kl(a, b):
    return float(np.sum(a*np.log2(a/b)))


def finite_bounds():
    print("1   Finite bound, p=1/5, total cost 20 bits")
    m, d, k = 65536, 2048, 192
    bad = F(sum(comb(m, i) for i in range(1, k+1)), 2**d)
    require(bad < F(1, 10**48))
    # Positive Taylor terms certify ln 2 < 0.70 and ln 10 < 2.31.
    for rate, value in [(F(7, 10), 2), (F(231, 100), 10)]:
        require(sum(rate**j/factorial(j) for j in range(11)) > value)
    xi = F(105, 1000)
    require(F(d, 2*m)*F(7, 10) < xi**2)
    lower = F(3, 5)-F(d, m)-2*xi
    require(lower > F(358, 1000))
    tau = F(29, 100)
    for gap in (tau-F(1, 5), F(1, 2)-xi-tau):
        require(gap > 0 and 2*m*gap**2 > 450*F(231, 100))
    success = F(1, 2)+2**10*F(15, 17)**(k+1)
    require(success < F(500000034, 10**9))
    print("    row failure <= %.6g, sigma > %.6f" % (float(bad), float(lower)))
    print("    joint error < 10^-450, success bound %.12f (rounded)" % float(success))
    lo, hi = 0., 0.5
    for _ in range(60):
        x = (lo+hi)/2
        if h(x) > 0.5:
            hi = x
        else:
            lo = x
    close(h(hi), 0.5)
    print("    p_star = %.13f" % hi)
    vals = [gamma((1-.8**j)/2) if j%2 else 0. for j in range(1, 10)]
    print("    p=.10, theta=1, formula (10), lags 1 to 9")
    print("   ", " ".join("%.8f" % x for x in vals))


def paths(P, pi, T):
    """Enumerate all paths and flatten to a matrix (even records, odd records)."""
    n = len(pi)
    ids = np.indices((n,)*(T+1), dtype=np.int16).reshape(T+1, -1)
    prob = pi[ids[0]]
    for a, b in zip(ids, ids[1:]):
        prob *= P[a, b]
    axes = list(range(0, T+1, 2))+list(range(1, T+1, 2))
    ans = prob.reshape((n,)*(T+1)).transpose(axes).reshape(n**(T//2+1), -1)
    close(ans.sum(), 1.)
    return ans


def difference(Fwd, Alt):
    rows = Fwd.sum(axis=1)
    cols = Fwd.sum(axis=0)
    close(rows, Alt.sum(axis=1))
    close(cols, Alt.sum(axis=0))
    normed = (Fwd-Alt)/np.sqrt(np.outer(rows, cols))
    return np.linalg.svd(normed, compute_uv=False)[0]


def sign_chains():
    print("2   Binary chain, all lengths from 1 to 15 transitions")
    for p in (0.10, 0.20, 0.39):
        Q = np.array([[1-p, p], [p, 1-p]])
        rho = []
        for T in range(1, 16):
            A = paths(Q, np.array([.5, .5]), T)
            rho.append(difference(A, np.outer(A.sum(1), A.sum(0))))
        close(rho[0], 1-2*p)
        require(max(rho) <= kappa(p)+1e-12)
        print("    p=%.2f    max rho=%.8f    kappa=%.8f" % (p, max(rho), kappa(p)))


def qlaw(m, W, p):
    def f(j):
        return p**j*(1-p)**(m-j)
    return np.array([sum(f((z^a).bit_count()) for a in W)/len(W)
                     for z in range(1 << m)])


def affine():
    print("3   Affine example with 16 states, m=2, W={00,11}, v=01")
    p, v, m = .2, 1, 2
    W = [0, 3]
    q = qlaw(m, W, p)
    states = np.arange(16)
    a, b = states//4, states%4
    pi = np.full(16, 1/16)
    P = q[b[:, None]^a]*q[a[:, None]^b^v]
    close(pi@P, pi)
    close(P@P, (P@P).T)
    require(np.max(np.abs(P-P.T)) > 1e-3)
    values = []
    for j in range(1, 10):
        Q = np.linalg.matrix_power(P, j)
        J = pi[:, None]*Q
        sig = kl(J, J.T)/(2*m)
        qj = qlaw(m, W, (1-(1-2*p)**j)/2)
        expected = kl(qj, qj[np.arange(4)^v])/m if j%2 else 0.
        close(sig, expected)
        if j%2:
            require(sig > 0.)
        values.append(sig)
    print("    finite sigma_j, j=1..5", " ".join("%.9f" % x for x in values[:5]))
    for T in range(1, 4):
        A, B = paths(P, pi, T), paths(P.T, pi, T)
        shift = sum((4*v+v)*16**j for j in range((T+1)//2))
        close(B, A[:, np.arange(A.shape[1])^shift])
        delta = difference(A, B)
        require(delta <= 2*kappa(p)**2 + 1e-12)
        print("    T=%d    delta=%.8f    bound=%.8f" % (T, delta, 2*kappa(p)**2))
    # One word in moving coordinates, with a higher minimum weight.
    p, m, W = .3, 3, [0, 3, 5, 6]
    q = qlaw(m, W, p)
    idx = np.arange(8)[:, None]^np.arange(8)
    pi = np.full(8, 1/8)
    ds = [difference(paths(q[idx], pi, T), paths(q[idx^v], pi, T))
          for T in range(1, 6)]
    require(max(ds) < 2*kappa(p)**3 + 1e-12)
    print("    m=3, k=2, one word in moving coordinates, T=1..5")
    print("    max delta=%.8f    bound=%.8f" % (max(ds), 2*kappa(p)**3))


def binomial(n, p):
    return np.array([comb(n, i)*p**i*(1-p)**(n-i) for i in range(n+1)])


def leak(m, p):
    """Compute Eq. (9) exactly up to rounding for W spanned by the all-ones vector.
    Condition on the shared flip word in the forward case. In the reverse case
    the two words are independent. Odd m avoids nearest-word ties.
    """
    require(m % 2 == 1)
    weights = binomial(m-1, p)
    first, second = 0., 0.
    for j, mass in enumerate(weights):
        # Conditional count of discrepancies among the other m-1 positions.
        a = np.convolve(binomial(j, 1-p), binomial(m-1-j, p))
        for bit, val in [(0, 1-p), (1, p)]:
            p1 = p if bit == 0 else 1-p
            mean = sum(((-1)**x)*(2*a[:m//2+1-x].sum()-1)*pr
                       for x, pr in [(0, 1-p1), (1, p1)])
            first += val*mass*mean
            second += val*mass*mean**2
    return (second-first**2)/4


def four_words():
    print("4   Four-word permutation, nearest-word test for the repetition mask")
    p, r = .1, .8
    target = (r**2-r**4)/4
    counts = [1, 5, 21, 65, 161]
    adv = [leak(m, p) for m in counts]
    for m, z in zip(counts, adv):
        print("    m=%3d    one-bit advantage %.10f" % (m, z))
    close(adv[0], 0.)
    require(abs(adv[-1]-target) < 1e-9)
    # Check the indexing of the two residuals directly with independent labels.
    for direction, common in [(1, 1), (-1, 0)]:
        X = [{('start', i)} for i in range(4)]
        frames = [X]
        for t in range(3):
            X = [X[(i-direction)%4] ^ {(t, i)} for i in range(4)]
            frames.append(X)
        A = frames[2][0] ^ frames[0][2]
        B = frames[3][1] ^ frames[1][3]
        require(len(A) == len(B) == 2 and len(A & B) == common)
    print("    limit %.10f" % target)


def fresh_label():
    print("5   Information example with 16 states, two length-2 blocks")
    p, beta = F(1, 5), F(1, 10)
    odd = 2*p*(1-p)
    draw = (F(1, 2)-odd)/(1-odd)
    # A conditional on S (coset parity), one block at a time.
    L0 = np.array([[1-draw, draw] if i in (0, 3) else [F(0), F(1)]
                   for i in range(4)], dtype=object)
    L = np.kron(L0, L0)
    def mass(i, bias):
        j = i.bit_count()
        return bias**j*(1-bias)**(2-j)
    G0 = np.array([[mass(x^c, p) for x in range(4)]
                  for c in (0, 3)], dtype=object)
    G = np.kron(G0, G0)
    H = np.array([[(mass(x^y, beta)+mass(x^y^3, beta))/2
                   for y in range(4)] for x in range(4)], dtype=object)
    P = L@H@G
    pi = np.array([F(1, 4)]*4, dtype=object)@G
    iid = np.tile(pi, (16, 1))
    require((G@L == F(1, 4)).all())
    require((P@P == iid).all() and (pi@P == pi).all())
    require(sum(pi) == 1 and len(set(pi)) > 1 and (P > 0).all())
    print("    rational arithmetic verified G L uniform, pi P = pi and P^2 = Pi")
    P, pi, iid = [x.astype(float) for x in (P, pi, iid)]
    info = kl(pi[:, None]*P, np.outer(pi, pi))/4
    require(0 < info <= min(.5, 1-h(float(p))))
    print("    mutual information per site %.9f" % info)
    for T in range(1, 4):
        delta = difference(paths(P, pi, T), paths(iid, pi, T))
        bound = (1-2*float(beta))**2
        require(0 < delta <= bound+1e-12)
        print("    T=%d    delta=%.8f    bound=%.8f" % (T, delta, bound))



def joint_examples():
    """Exhaust (12) in an example with two 3-bit repetition blocks.
    Here u=1, W={00,11} and beta is small. A row is the current state.
    Coset intervals and splitting probabilities are constructed over Q.
    """
    print("6   Joint example, interval draws and reverse likelihood for 64 states")
    for p0 in (F(1, 10), F(1, 5), F(1, 4), F(7, 20)):
        beta, l = F(1, 2000), 3
        def prob(x):
            j = x.bit_count()
            return p0**j*(1-p0)**(l-j)
        S = [min(i, i^7) for i in range(8)]
        left = F(0)
        split = []
        for i in range(4):
            mass = prob(i)+prob(i^7)
            overlap = max(F(0), min(left+mass, F(1, 2))-left)
            split.append(overlap/mass)
            left += mass
        require(left == 1 and sum(0 < x < 1 for x in split) <= 1)
        good = [split[s] in (0, 1) for s in S]
        labels = [int(split[s] == 0) for s in S]
        L0 = np.array([[split[s], 1-split[s]] for s in S], dtype=object)
        G0 = np.array([[prob(i^c) for i in range(8)]
                       for c in (0, 7)], dtype=object)
        require((G0@L0 == F(1, 2)).all())
        H = np.array([[1-beta, beta], [beta, 1-beta]], dtype=object)
        L = np.kron(L0, L0)
        flips = np.kron(H, H)
        mask = (np.eye(4, dtype=int)+np.eye(4, dtype=int)[::-1])*F(1, 2)
        G = np.kron(G0, G0)
        transition = L@mask@flips@G
        pi_exact = np.array([F(1, 4)]*4, dtype=object)@G
        require((pi_exact@transition == pi_exact).all())
        require(beta*((1-p0)/p0)**l <= 1)
        # Compare likelihoods for every possible active (X,Y) using rationals.
        Dstar = np.zeros((64, 64))
        ratios = []
        for y in range(64):
            for x in range(64):
                coords = [(a, b) for a, b in zip(divmod(x, 8), divmod(y, 8))
                          if good[b]]
                dist = min(sum((a^(7*(labels[b]^z))).bit_count() for a, b in coords)
                           for z in (0, 1))
                Dstar[x, y] = dist
                cap = 2**len(coords)*(1-p0)**(6-dist)*p0**dist
                require(transition[y, x] <= cap)
                if coords:
                    ratios.append(float(transition[y, x]/cap))
        P, pi = transition.astype(float), pi_exact.astype(float)
        close(P@P, np.tile(pi, (64, 1)))
        J = pi[:, None]*P
        groups = [4*S[i//8]+S[i%8] for i in range(64)]
        R = np.eye(16)[groups]
        close(J@R, np.outer(pi, pi@R))
        H_cond = -np.sum(J*np.log2(P))/6
        H_cross = -np.sum(J*np.log2(P.T))/6
        sigma = kl(J, J.T)/6
        info = kl(J, np.outer(pi, pi))/6
        close(H_cross-H_cond, sigma)
        p = float(p0)
        require(H_cond >= info-1e-12 and 0 < sigma <= gamma(p)+1e-12)
        require(sigma+info <= gamma(p)+h(p)+1e-12)
        require(H_cross+1e-12 >= -log2(1-p)+log2((1-p)/p)*np.sum(Dstar*J)/6-1/3)
        print("    p=%.2f    sigma=%.8f    M=%.8f    max ratio*=%.8f"
              % (p, sigma, info, max(ratios)))
    print("    * exact check against the tighter cap 2^(good blocks) times")
    print("      the no-flip likelihood bound, over pairs with a good block")
    print("    16,384 rational inequalities passed")
    print("7   Limiting table at theta=1 (individual maxima and joint endpoint)")
    for p in (.01, .05, .1, .1100278644383596, .15, .2):
        H = h(p)
        close(gamma(p)+H, -0.5*log2(p*(1-p)))
        print("    p=%.9f    %.5f    %.5f    %.5f" %
              (p, gamma(p), min(.5, 1-H), min(H, 1-H)))


if __name__ == "__main__":
    finite_bounds()
    sign_chains()
    affine()
    four_words()
    fresh_label()
    joint_examples()
    print("All finite diagnostics passed.")
