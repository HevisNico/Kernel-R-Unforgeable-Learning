"""Independent finite calculations for tomography.tex. No asymptotic inference."""
from itertools import product, combinations
from math import log2, sqrt
from functools import reduce
import numpy as np
from choi_bounds import z_witness, synthetic, panel_bounds, reverse, reduced

rng = np.random.default_rng(12617)
P = [np.eye(2), np.array([[0, 1], [1, 0]]),
     np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
def kron(*args):
    return reduce(np.kron, args)


def check(a, b, tol=1e-9):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def entropy(x):
    a = np.linalg.eigvalsh(x) if np.ndim(x) == 2 else np.asarray(x)
    a = a[a > 1e-12]
    return -np.dot(a, np.log2(a))


def rand(m, n):
    return rng.standard_normal((m, n))+1j*rng.standard_normal((m, n))


def isometry(m, n):
    q, r = np.linalg.qr(rand(m, n))
    return q*np.sign(np.diag(r).real)


def pure(x):
    return np.outer(x, x.conjugate())


def logm(x):
    d, u = np.linalg.eigh(x)
    assert d.min() > 0
    return (u*np.log2(d)) @ u.conj().T


def choi(kraus):
    check(sum(k.conj().T @ k for k in kraus), np.eye(kraus[0].shape[1]))
    return sum(pure(k.T.ravel()) for k in kraus)/kraus[0].shape[1]


def paulis(n):
    return [kron(*(P[i] for i in word)) for word in product(range(4), repeat=n)]


def probs(eta):
    return [(1+3*eta)/4]+[(1-eta)/4]*3


def noisy(W, n, eta):
    q = probs(eta)
    label_probs = [np.prod(x) for x in product(q, repeat=n)]
    return sum(p*(u @ W @ u.conj().T) for p, u in zip(label_probs,
               [kron(np.eye(2**n), x) for x in paulis(n)]))


def arrow(J):
    return np.trace(J @ (logm(J)-logm(reverse(J)))).real


def general():
    comparisons = effects = 0
    for n in (1, 2, 3):
        d = 2**n
        for rep in range(4):
            env = (1, 2, 3, 5)[rep]
            K = list(isometry(d*env, d).reshape(env, d, d))
            W = choi(K)
            if env == 1:
                check(reverse(W), choi([K[0].conj().T]))
            check(reduced(W, 2*n, range(n)), np.eye(d)/d)
            for eta in (.25, .8):
                q = probs(eta)
                ell = log2(q[0]/q[1])
                gamma = (q[0]-.25)*ell
                J = noisy(W, n, eta)
                a = arrow(J)
                check(a, np.trace((J-reverse(J)) @ logm(J)).real)
                data = {tuple(range(n)): J}
                edges = list(combinations(range(n), 2))
                result = panel_bounds(n, edges, 1, eta, data)
                check(result["lower_bits_per_site"], a/n)
                check(result["upper_bits_per_site"], a/n)
                # Synthetic Hermitian estimates, with known trace-norm error.
                for radius in (1e-9, 1e-4, .11):
                    B = rand(d*d, d*d)
                    B = B + B.conj().T
                    B -= np.eye(d*d)*np.trace(B)/(d*d)
                    B *= radius/np.linalg.norm(B, ord="nuc")
                    limits = panel_bounds(n, edges, 1, eta, {tuple(range(n)): J+B},
                                          {tuple(range(n)): radius})
                    assert limits["lower_bits_per_site"] <= a/n+1e-9
                    assert limits["upper_bits_per_site"] >= a/n-1e-9
                    comparisons += 1
                for l in range(1, n+1):
                    keep = range(n+l)
                    scale = 2**(l-n)
                    w = reduced(W, 2*n, keep)
                    m = reduced(J, 2*n, keep)
                    r = reduced(reverse(J), 2*n, keep)
                    ops = [kron(np.eye(d), x) for x in paulis(l)]
                    povm = np.array([x @ w @ x.conj().T/scale for x in ops])
                    check(povm.sum(axis=0), np.eye(d*2**l))
                    weights = np.array([np.prod(t) for t in product(q, repeat=l)])
                    check(m, scale*np.einsum("i,ijk->jk", weights, povm))
                    assert entropy(m) >= l*entropy(q)-log2(scale)-1e-9
                    lower = np.einsum("i,ijk->jk", np.log2(weights), povm)
                    assert np.linalg.eigvalsh(logm(m/scale)-lower).min() > -1e-9
                    for i in range(l):
                        ids = [j for j, t in enumerate(product(range(4), repeat=l)) if not t[i]]
                        effect = povm[ids].sum(axis=0)
                        assert np.trace(m @ effect).real >= .25-1e-9
                        effects += 1
                    asym = .5*np.linalg.norm(J-reverse(J),ord="nuc")
                    z = np.trace((m-r) @ logm(m)).real
                    assert z <= l*(gamma+ell*asym)+1e-9
    print("Noncommuting Choi estimates with error bars:", comparisons)
    print("Single-output effects for full and rectangular channels:", effects)


def triangle():
    u = np.eye(8)[:, [(x >> 1) | ((x & 1) << 2) for x in range(8)]]
    c = 0
    for eta in (.05, .25, .65, .8, .97):
        q = probs(eta)
        gamma = (q[0]-.25)*log2(q[0]/q[1])
        for rotate in (False, True):
            J = noisy(choi([u if rotate else np.eye(8)]), 3, eta)
            check(arrow(J), 3*gamma*rotate)
            if rotate:
                for i in range(3):
                    check(reduced(J,6,[i,i+3]),np.eye(4)/4)
            js = {(3*i,3*i+1,3*i+2):J for i in range(4)}
            edges = [(i,3*(i//3)+(i+1)%3) for i in range(12)]
            out = panel_bounds(12, edges, 1, eta, js)
            check(out["upper_bits_per_site"], gamma*rotate)
            check(out["lower_bits_per_site"], gamma*rotate)
            c += 1
    print("Exact four-triangle rates and reversals:", c)
    print("Population cycle at eta=0.8: %.9f bits/site" % (.6*log2(17)))


def collective():
    U = np.eye(8)[:, [(x >> 1)|((x & 1)<<2) for x in range(8)]]
    for eta in (.2, .5, .8, .95):
        q = probs(eta)
        labels = list(product(range(4), repeat=3))
        v = np.array([sum(np.prod([q[g ^ j] for j in word]) for g in range(4))/4
                      for word in labels])
        for rotate in (False, True):
            V = U if rotate else np.eye(8)
            J = noisy(choi([kron(a,a,a) @ V/2 for a in P]),3,eta)
            check(entropy(J), entropy(v))
            for i in range(3):
                check(reduced(J,6,[i,i+3]),np.eye(4)/4)
            first = kron(P[3],P[3],P[0],P[0],P[3],P[3])
            check(np.trace(first @ J),eta**2*rotate)
            check(np.trace(first @ reverse(J)),0.)
            if rotate:
                # The reverse state is uniform in the forward Bell basis.
                bell = np.stack([(m @ U).T.ravel()/sqrt(8) for m in paulis(3)],axis=1)
                check((bell.conj().T @ reverse(J) @ bell).diagonal(),np.full(64,1/64))
            check(arrow(J),(-np.log2(v).mean()-entropy(v))*rotate)
        if eta == .8:
            print("Masked cycle, eta=0.8, exact Choi arrow: %.9f bits/site" %
                  (arrow(J)/3))
        if eta == .95:
            assert 3-entropy(J) > .14
            print("Masked cycle, eta=0.95, coherent information: %.9f bits/block" %
                  (3-entropy(J)))


def boundary():
    # Three-site star. Basis-controlled flips send the center to two leaves.
    # Split off one leaf. Only the other leaf has an interior output.
    cases = 0
    edges = [(0,1),(0,2)]
    U = np.eye(8)[:, [x ^ (3 if x & 4 else 0) for x in range(8)]]
    V = np.eye(8)[:, [x ^ (1 if x & 4 else 0) for x in range(8)]]
    for unitary in (U, V, np.eye(8)):
        for eta in (.1,.4,.7,.94):
            J = noisy(choi([unitary]),3,eta)
            a = arrow(J)/3
            # R=2 bounds the full cone even for coherent input.
            for radius in (2,):
                parts = {(0,1):reduced(J,6,[0,1,3,4]), (2,):reduced(J,6,[2,5])}
                out = panel_bounds(3,edges,radius,eta,parts)
                assert out["lower_bits_per_site"]-1e-10 <= a <= out["upper_bits_per_site"]+1e-10
                cases += 1
            # Measure inputs in Z and reprepare the permuted bits. This channel
            # has true radius one, and now the split has one retained site.
            J = np.diag(np.diag(J))
            parts = {(0,1):reduced(J,6,[0,1,3,4]), (2,):reduced(J,6,[2,5])}
            out = panel_bounds(3,edges,1,eta,parts)
            assert out["boundary_sites"] == 2
            assert out["lower_bits_per_site"]-1e-10 <= arrow(J)/3 <= out["upper_bits_per_site"]+1e-10
            cases += 1
    print("Partitions with omitted boundary outputs:", cases)


def pilots():
    # Four-bit binary rows. For width two, distinct nonzero rows suffice.
    # Two disjoint bases plus four payload rows.
    rows = (1,2,4,8,3,5,9,14,6,7,10,11)
    def mask(s):
        return tuple((s & row).bit_count()%2 for row in rows)
    lutx = {mask(s)[:4]:mask(s)[8:] for s in range(16)}
    lutz = {mask(s)[4:8]:mask(s)[8:] for s in range(16)}
    assert len(lutx)==len(lutz)==16
    labels = []
    for a,b in product(range(16), repeat=2):
        x,z = mask(a),mask(b)
        assert lutx[x[:4]] == x[8:] and lutz[z[4:8]] == z[8:]
        labels.append(x[:4]+z[4:8]+tuple(2*i+j for i,j in zip(x[8:],z[8:])))
    for i,j in combinations(range(len(rows)),2):
        count = np.zeros((2+(i>=8)*2,2+(j>=8)*2),dtype=int)
        for word in labels:
            count[word[i],word[j]] += 1
        assert np.all(count==count.flat[0])
    # The noise acts before the masks. Keep a reference entangled with the
    # payload, then apply and invert every mask to the channel output.
    trials = 0
    for beta in (.13,.37):
        for phi in (.1,.7,1.3):
            c,s = np.cos(phi),np.sin(phi)
            bath = np.array([[1,0,0,0],[0,c,s,0],[0,-s,c,0],[0,0,0,1]])
            kraus = [np.sqrt(pr)*bath[k::2,j::2] for j,pr in enumerate([1-beta,beta])
                     for k in (0,1)]
            rho = np.array([[.4,.15j],[-.15j,.6]])
            y = sum(A @ rho @ A.conj().T for A in kraus)
            check(y[1,1], c*c*.6+s*s*beta)
            check(y[0,1],c*rho[0,1])
            entangled = choi(kraus)
            for t in labels:
                # The four independent reference-payload input pairs
                # factor before masking. Invert each using only pilot data.
                for x,z in zip(lutx[t[:4]],lutz[t[4:8]]):
                    u = kron(P[0],P[1 if x else 0] @ P[3 if z else 0])
                    check(u.conj().T @ (u @ entangled @ u.conj().T) @ u,entangled)
                trials += 1
    print("Pauli labels: 256 source pairs, all 66 two-site panels uniform")
    print("Thermal channel recovery with reference and measured pilots:",trials)


def decoupling():
    # Verify the exact Haar second moment by contracting the two Wick
    # pairings directly. Also test the trace-norm decoupling bound on
    # random projections with a fixed memory entangled with the reference.
    trials = 0
    for d, l in ((8,1),(8,2),(16,2),(16,4)):
        f = 2
        sigma = np.kron(np.eye(d//2)/(d//2),pure(np.eye(2).ravel()/sqrt(2)))
        assert np.linalg.eigvalsh((f/d)*np.eye(d*f)-sigma).min() >= -1e-10
        H = sqrt(f)*(sigma-np.eye(d*f)/(d*f))
        a = l*(l*d-1)/(d*(d*d-1))
        b = l*(d-l)/(d*(d*d-1))
        check(a*d*d+b*d,l*l)
        check(a*d+b*d*d,l)
        h = H.reshape(d,f,d,f)
        contracted = (a*np.einsum("ijkl,klij->", h,h)
                      + b*np.einsum("ijil,klkj->",h,h))
        check(contracted,a*np.trace(H @ H))
        norms = []
        sqs = []
        for _ in range(1200):
            V = isometry(d,l)
            X = np.kron(V,np.eye(f))
            small = (d/l)*X.conj().T @ H @ X
            norms.append(np.linalg.norm(small/sqrt(f),ord="nuc"))
            sqs.append(np.trace(small @ small).real)
            trials += 1
        # Sampling is only a sanity check; the exact identities are above.
        check(np.mean(sqs),(d/l)**2*contracted.real,.04)
        assert np.mean(norms) <= f*sqrt(l/d)+1e-8
    print("Sampled compressions of an entangled state:",trials)


def shots():
    for rotate,masked in product((True,False),repeat=2):
        obs,cfg = synthetic(rotate=rotate,masked=masked)
        result = z_witness(obs,**cfg)
        lower = result["lower_bits_per_site"]
        assert .05 < lower < .22 if rotate else lower==0.
        print("Simulated %s %s, 4096 shots, 95%% lower bound: %.9f bits/site" %
              ("masked" if masked else "bare", "cycle" if rotate else "copy",lower))
        try:
            z_witness(obs,cfg["edges"],1,[(0,1),(1,2)])
        except ValueError:
            pass
        else:
            raise AssertionError("Overlapping cones were accepted")


if __name__ == "__main__":
    general()
    triangle()
    collective()
    boundary()
    pilots()
    decoupling()
    shots()
    print("Finite checks passed. Simulations do not establish the asymptotic claims.")
