"""Small-word checks of the energy identities in Sections 5 and 6.

Run with assertions enabled and NumPy installed. Tolerances only enter
these supplementary checks. The cut certificate uses exact integers.
"""
from random import Random
import numpy as np


def low(k):
    return (1 << k) - 1


def valuation(h):
    return (h & -h).bit_length() - 1


def project(data, mask, axis):
    # Average along every bit fibre, retaining the original array shape.
    while mask:
        bit = mask & -mask
        indices = np.arange(data.shape[axis]) ^ bit
        data = (data + np.take(data, indices, axis=axis)) / 2
        mask ^= bit
    return data


def square(z):
    return np.mean(np.abs(z)**2)


def main():
    rng = Random(260512)
    count = 0
    for n in range(5, 9):
        N = 1 << n
        xy = np.multiply.outer(np.arange(N), np.arange(N))
        roots = np.exp(2j*np.pi*np.arange(N)/N)
        def mean(h, A, B):
            table = roots[(xy*h) % N]
            return project(project(table, A, 0), B, 1)
        for _ in range(125):
            p = rng.randrange(2, n)
            L = rng.randrange(p, n+1)
            A = rng.randrange(N) & ~low(p)
            B = rng.randrange(1 << (n-L)) & ~3
            h = rng.randrange(1, 1 << p)
            v = valuation(h)
            M = mean(h, A, B)
            # Extra matching before smoothing in (16).
            lost = A & low(max(p,L-v))
            M2 = mean(h, A ^ lost, B)
            assert abs(square(M) - 2**(-lost.bit_count())*square(M2)) < 1e-11
            # Vanishing valuations in (10).
            for e in (0, 1):
                if A & (1 << (n-1-v-e)):
                    assert np.max(np.abs(M[:,1<<e::2<<e])) < 1e-11
            # Orthogonality in the top R common digits in the high test.
            R = rng.randrange(2,n-1)
            A = rng.randrange(N) & ~low(R)
            B = rng.randrange(1 << (n-R)) & ~3
            h1, h2 = rng.sample(range(1,N), 2)
            M1, M2 = mean(h1,A,B), mean(h2,A,B)
            product = M1*M2.conj()
            left = project(product, low(R) << (n-R), 1)
            x = np.arange(N)[:,None]
            right = np.where((h1-h2)*x % (1 << R) == 0,
                             product[:,np.arange(N) % (1 << (n-R))],0)
            assert np.max(np.abs(left-right)) < 1e-10
            # Compare the full cross moment in (17) with the restricted sum.
            z = rng.randrange(2, n+1)
            v = rng.randrange(z)
            m, k = z-v, n-z
            A, B = rng.randrange(1 << m), rng.randrange(1 << k)
            i, j = 2*rng.randrange(1,15)+1, 2*rng.randrange(1,15)+1
            lhs = np.mean(mean(i << v,A,B)*mean(j << v,A,B).conj())
            x = np.arange(1 << m)[:,None]
            y = np.arange(1 << k)[None,:]
            xp = x*(i*pow(j,-1,1 << m)) % (1 << m)
            yp = y*(i*pow(j,-1,1 << k)) % (1 << k)
            ok = (((x ^ xp) & ~A) == 0) & (((y ^ yp) & ~B) == 0)
            terms = roots[(((i*x*y-j*xp*yp) << v) % N)]
            rhs = np.mean(ok*terms)*2**(-A.bit_count()-B.bit_count())
            assert abs(lhs-rhs) < 1e-11
            count += 1
    print(count, "random configurations passed.")


if __name__ == "__main__":
    main()

