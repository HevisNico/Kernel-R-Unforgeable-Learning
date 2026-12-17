"""Finite illustrations of the reading, simulation and joint coding arguments.

Run with Python 3.10+ and NumPy. These tests do not establish limiting rates.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, log2, sqrt
import numpy as np
from check_tomography import (P, arrow, check, choi, entropy, isometry, kron,
                              noisy, paulis, probs, pure, reduced)


def path():
    # Build words from edge signs, without sampling. Integers stand for bits.
    L = 8
    words = [[(e ^ (e << 1)) ^ x for e in range(1 << (L-1))] for x in (0, 1)]
    for x, support in enumerate(words):
        assert len(set(support)) == 1 << (L-1)
        assert all(w.bit_count() % 2 == x for w in support)
    for mask in range(2**L - 1):
        a, b = [Counter(w & mask for w in side) for side in words]
        assert a == b and len(a) == 2**mask.bit_count()
        assert len(set(a.values())) == 1
    # Independent flips. Count even error patterns and the binomial tail exactly.
    good = sum(9**(L-w.bit_count()) for w in range(1 << L) if w.bit_count()%2 == 0)
    assert 2*good == 10**L + 8**L
    B = 401
    bad = 10**L-good
    err = Fraction(sum(comb(B, j)*good**j*bad**(B-j) for j in range(B//2 + 1)),
                   10**(L*B))
    assert Fraction(354908697274, 10**15) < err < Fraction(354908697275, 10**15)
    print(f"Path: {2**L-1} proper subsets per segment, {L*B} sites, "
          f"majority error {float(err):.15f}.")


def two_labels():
    # First two Pauli coordinates hold separate labels. The third is a pilot.
    # Subtracting the pilot cancels the shared mask. Check maximum likelihood.
    triples = list(product(range(4), repeat=3))
    pairs = list(product(range(4), repeat=2))
    for eta in (1., .8):
        q = probs(eta)
        law = np.array([[sum(q[a^x^g]*q[b^y^g]*q[c^g] for g in range(4))/4
                         for a, b, c in triples] for x, y in pairs])
        check(law.sum(axis=1), 1)
        guess = [pairs.index((a^c, b^c)) for a, b, c in triples]
        check(law[guess, np.arange(64)], law.max(axis=0))
        success = law.max(axis=0).sum()/16
        check(success, sum(v**3 for v in q))
        check(success, 1. if eta == 1 else .6145)
        print(f"Two labels: 16 pairs, eta={eta:.1f}, best Bell decoding {success:.6f}.")
    # Check against quantum channels, including input references. The Pauli
    # at the second output can be sent before the known permutation instead.
    cycle = np.eye(8)[:, [(x >> 1)|((x & 1)<<2) for x in range(8)]]
    for rotate, perm in enumerate((np.eye(8), cycle)):
        ideal = choi([kron(a, a, a) @ perm/2 for a in P])
        base = noisy(ideal, 3, .8)
        sigma = arrow(base)/3
        check(sigma, 1.022783654*rotate)
        bell = np.stack([(m @ perm).T.ravel()/sqrt(8) for m in paulis(3)], axis=1)
        for i, (x, y) in enumerate(pairs):
            W = kron(np.eye(8), P[x], P[y], P[0])
            J = W @ base @ W.conj().T
            check(bell.conj().T @ J @ bell, np.diag(law[i]))
            check(arrow(J)/3, sigma)
            for site in range(3):
                check(reduced(J, 6, [0, 1, 2, site+3]), np.eye(16)/16)
        print(f"All 16 shifts preserve three full one-output resets and "
              f"arrow {abs(sigma):.9f} bits/site.")


def type_alphabet():
    # Two distinct length-three type words. The chosen subspace has d=2.
    embed = np.eye(8)[:, [1, 4]]
    for repeat in range(8):
        # Independent complex changes of basis and a nonunital channel.
        U = isometry(2, 2)
        basis = kron(U, U, U) @ embed
        K = list(isometry(4, 2).reshape(2, 2, 2))
        assert np.linalg.norm(sum(k @ k.conj().T for k in K)-np.eye(2)) > 1e-5
        maps = [kron(*ops) @ basis for ops in product(K, repeat=3)]
        ensemble = [choi([m @ p for m in maps]) for p in P]
        avg = sum(ensemble)/4
        out = sum(m @ m.conj().T for m in maps)/2
        env = np.array([[np.trace(a @ b.conj().T)/2 for b in maps] for a in maps])
        check(avg, kron(np.eye(2)/2, out))
        for p, state in zip(P, ensemble):
            R = kron(p.T, np.eye(8))
            check(state, R @ ensemble[0] @ R.conj().T)
            check(entropy(state), entropy(env))
        check(entropy(avg)-sum(map(entropy, ensemble))/4,
              1+entropy(out)-entropy(env))
    print("Type alphabet: 8 nonunital channels, 32 orbit states and entropy checks.")


def extensions():
    # A public dilation V: A -> I E. The label picks a channel on E.
    # The return link is depolarization. Test Choi domination before
    # wiring up a quantum memory and an adaptive second use.
    q = probs(.8)
    lam = 4*q[0]
    state = pure(np.array([1., 0., 0., 1.])/sqrt(2))
    adapt = isometry(8, 8)
    for rep in range(6):
        V = isometry(4, 2)
        visible = choi([V.reshape(2, 2, 2)[:, j, :] for j in range(2)])
        common = kron(visible, np.eye(2)/2)
        for label in range(4):
            K = list(isometry(4, 2).reshape(2, 2, 2))
            channel = [sqrt(prob)*kron(np.eye(2), p @ k) @ V
                       for prob, p in zip(q, P) for k in K]
            J = choi(channel)
            check(reduced(J, 3, (0, 1)), visible)
            assert np.linalg.eigvalsh(lam*common-J).min() >= -1e-10
            # Replacing the returned qubit by a fair reset erases the label.
            blind = [kron(np.eye(2), p @ k) @ V/2 for p in P for k in K]
            check(choi(blind), common)

            def trial(ops):
                def step(rho, mem):
                    A = [kron(k, np.eye(mem)) for k in ops]
                    return sum(k @ rho @ k.conj().T for k in A)
                first = step(state, 2)
                return step(adapt @ first @ adapt.conj().T, 4)

            actual, baseline = trial(channel), trial(blind)
            check(np.trace(actual), 1)
            assert np.linalg.eigvalsh(lam**2*baseline-actual).min() >= -1e-10
            if label == 0:
                reference = baseline
            else:
                check(baseline, reference)
    print("Feedback: 24 extensions, one-call Choi order and adaptive two-call order.")


def programs():
    # Program qubit controls a Pauli, then is measured in the X basis.
    count = 0
    for A in paulis(2)[1:]:
        I = np.eye(4)

        def U(a):
            return np.cos(a)*I + 1j*np.sin(a)*A

        for phi in (-.31, -.002, 0., .05, .73):
            minus_run = I
            for r in range(6):
                a = phi*2**r
                prog = np.array([np.cos(a), 1j*np.sin(a)])
                plus, minus = [(prog[0]*I+s*prog[1]*A)/sqrt(2) for s in (1, -1)]
                for k in (plus, minus):
                    check(k.conj().T @ k, I/2)
                check(plus @ minus_run, U(phi)/sqrt(2**(r+1)))
                minus_run = minus @ minus_run
                count += 1
            check(U(phi*64) @ minus_run, U(phi)/8)
    print(f"Remote rotations: {count} sign corrections, including entangling Paulis.")


def rates():
    q = probs(.8)
    rates = [.5*(1-entropy([.1, .9])), .5*(2-entropy(q)),
             .5*log2(4*q[0]), .5*(q[0]-.25)*log2(q[0]/q[1])]
    printed = [f"{v:.4f}" for v in rates]
    assert printed == ["0.2655", "0.5762", "0.8828", "1.2262"]
    print("Example at theta=1/2, eta=0.8, bits/site:", ", ".join(printed))


if __name__ == "__main__":
    path()
    two_labels()
    type_alphabet()
    extensions()
    programs()
    rates()
