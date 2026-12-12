"""Independent finite audit of Quadratic certificates for hidden identities.
Run with Python 3.12 and NumPy, without -O. These are fresh test inputs.
"""
from itertools import combinations, permutations, product
from fractions import Fraction as F
import numpy as np


def grid(rows, cols):
    return np.ix_(list(rows), list(cols))


def pivots(matrix, p):
    a = matrix.copy() % p
    lead = []
    for j in range(a.shape[1]):
        k = len(lead)
        rows = np.flatnonzero(a[k:, j])
        if not len(rows):
            continue
        i = k + int(rows[0])
        a[[k, i]] = a[[i, k]]
        a[k] = (a[k] * pow(int(a[k, j]), -1, p)) % p
        factors = a[:, j].copy()
        factors[k] = 0
        a = (a - factors[:, None]*a[k]) % p
        lead.append(j)
    return lead, a


def rank(matrix, p):
    return len(pivots(matrix, p)[0])


def inverse(a, p):
    n = len(a)
    eye = np.eye(n, dtype=np.int64)
    lead, b = pivots(np.column_stack((a, eye)), p)
    assert a.shape == (n, n) and lead == list(range(n))
    out = b[:, n:]
    assert np.array_equal(a @ out % p, eye)
    return out


def complete(a, p):
    # Five row names with two scalar coordinates per name.
    best = (0, [], [])
    for mask in range(1, 16):
        left = [i for i in range(10) if (mask >> (i//2)) & 1]
        right = [i for i in range(10) if i not in left]
        cross = a[grid(left, right)]
        cols = pivots(cross, p)[0]
        if len(cols) > best[0]:
            rows = pivots(cross[:, cols].T, p)[0]
            best = len(cols), [left[i] for i in rows], [right[i] for i in cols]
    r, rows, cols = best
    if r == 0:
        assert not np.any(a)
        return a.copy(), 0, 0
    N = a[:, cols] @ inverse(a[grid(rows, cols)], p) @ a[rows, :] % p
    used = {i//2 for i in rows + cols}
    extra = set()
    for i, j in product(range(10), repeat=2):
        if i//2 in used or j//2 in used:
            continue
        if i//2 != j//2:
            assert N[i, j] == a[i, j]
        elif N[i, j] != N[j, i]:
            extra.add(i//2)
    assert len(extra) <= 2*r
    M = N.copy()
    for i in range(10):
        if i//2 in used | extra:
            M[i,:] = a[i,:]
            M[:,i] = a[:,i]
    assert np.array_equal(M, M.T)
    for i, j in permutations(range(5), 2):
        block = np.s_[2*i:2*i+2, 2*j:2*j+2]
        assert np.array_equal(M[block], a[block])
    assert rank(M, p) <= (1+8*2)*r
    return M, r, len(extra)


def matrix_tests():
    rng = np.random.default_rng(12801)
    words = np.array(list(product(range(3), repeat=5)))
    X = np.eye(3, dtype=np.int64)[words][:,:,1:].reshape(-1, 10)
    total = skew = nonzero_diagonal = 0
    for p in (2, 3, 5):
        for trial in range(120):
            a = np.zeros((10,10), dtype=np.int64)
            if trial % 4 == 0:
                v = rng.integers(p, size=(10, 1+trial%3))
                a = v @ v.T % p
            elif trial % 4 != 1:
                size = 6 if trial % 4 == 2 else 10
                z = rng.integers(p, size=(size,size))
                a[:size,:size] = (np.triu(z,1) + np.triu(z,1).T) % p
            for i in range(0,10,2):
                a[i:i+2,i:i+2] = 0
            M, r, extra = complete(a, p)
            skew += int(extra > 0)
            nonzero_diagonal += int(np.any(np.diag(M)))
            V = M[:, pivots(M,p)[0]]
            basis_rows = pivots(V.T,p)[0]
            B = np.zeros((V.shape[1], 10), dtype=np.int64)
            B[:,basis_rows] = inverse(V[basis_rows,:],p)
            D = B @ M @ B.T % p
            assert np.array_equal(D, D.T)
            lift = V @ D @ V.T
            assert np.array_equal(lift % p, M)
            pair = sum(a[i,j]*X[:,i]*X[:,j] for i,j in combinations(range(10),2))
            if p == 2:
                sums = X @ V % 4
                got = ((sums @ D)*sums).sum(axis=1) - X @ np.diag(lift)
                assert np.array_equal(got % 4, (2*pair) % 4)
            else:
                sums = X @ V % p
                got = ((sums @ D)*sums).sum(axis=1) - X @ np.diag(M)
                assert np.array_equal(got * pow(2,-1,p) % p, pair % p)
            total += len(words)
    assert total == 87480 and skew > 0 and nonzero_diagonal > 0
    print("Matrix checks", total, "skew corrections", skew,
          "nonzero completed diagonals", nonzero_diagonal)


def largest_independent(a, graph, p):
    n = len(a)
    for h in range(n//2, 0, -1):
        for rows in combinations(range(n),h):
            for cols in combinations(range(n),h):
                names = rows + tuple(n+j for j in cols)
                if any(graph[i,j] for i,j in combinations(names,2)):
                    continue
                if rank(a[grid(rows,cols)],p) == h:
                    return list(rows), list(cols)
    return [], []


def graph_tests():
    rng = np.random.default_rng(12802)
    checked = losses = corrected = nonempty = 0
    for trial in range(300):
        n = 6
        graph = np.zeros((2*n, 2*n), dtype=bool)
        for i in range(n):
            graph[i,n+i] = graph[n+i,i] = True
        p = (2,3,5)[trial % 3]
        if trial % 5 == 0:
            p = 2
            a = (np.eye(n,dtype=np.int64) + 1) % p
        else:
            for i,j in combinations(range(2*n),2):
                if rng.random() < 0.12:
                    graph[i,j] = graph[j,i] = True
            if trial % 5 == 1:
                a = np.eye(n, dtype=np.int64)
            else:
                while True:
                    a = rng.integers(p, size=(n,n))
                    if rank(a,p) == n:
                        break
        rows, cols = largest_independent(a, graph, p)
        h = len(rows)
        used = rows + [n+j for j in cols]
        allowed = [i for i in range(2*n) if i not in used
                   and not any(graph[i,k] for k in used)]
        left = [i for i in allowed if i < n]
        right = [i-n for i in allowed if i >= n]
        K = a[grid(left,right)]
        correction = np.zeros_like(K)
        if h:
            correction = (a[grid(left,cols)] @ inverse(a[grid(rows,cols)],p)
                          @ a[grid(rows,right)]) % p
        residual = (K - correction) % p
        assert rank(correction,p) <= h
        assert rank(residual,p) >= rank(K,p)-h
        edges = [(left[i],n+right[j]) for i,j in zip(*np.nonzero(residual))]
        assert all(graph[i,j] for i,j in edges)
        initial = len(edges)
        matching = []
        while edges:
            i,j = edges.pop()
            matching.append((i,j))
            forbidden = {i,j} | set(np.flatnonzero(graph[i] | graph[j]))
            edges = [(x,y) for x,y in edges if x not in forbidden and y not in forbidden]
        degree = int(graph.sum(axis=1).max())
        assert len(matching)*2*(degree+1)*degree >= initial
        for e,f in combinations(matching,2):
            assert not any(graph[i,j] for i in e for j in f)
        nonempty += int(bool(matching))
        corrected += int(bool(matching) and np.any(correction))
        for k in range(len(matching)+1):
            for pairs in combinations(matching,k):
                l = [i for i,j in pairs]
                r = [j-n for i,j in pairs]
                diag = residual[grid([left.index(i) for i in l],
                                     [right.index(j) for j in r])]
                assert np.count_nonzero(diag) == k and np.all(np.diag(diag))
                u = rank(a[grid(l,r)],p)
                assert u >= k-h
                losses += int(u < k)
                checked += 1
        # The independent minor under independent thinning at rate 1/2.
        rank_sum = 0
        for bits in product(range(2),repeat=2*h):
            l = [i for i,b in zip(rows,bits[:h]) if b]
            r = [i for i,b in zip(cols,bits[h:]) if b]
            rank_sum += rank(a[grid(l,r)],p)
        assert 4*rank_sum >= h * 2**(2*h)
    assert corrected and losses and nonempty
    print("Graphs 300, nonempty matchings", nonempty, "with correction", corrected,
          "subsets", checked, "actual losses", losses)


def trace_tests():
    rng = np.random.default_rng(12803)
    x = np.array(list(product(range(2),repeat=4)),dtype=np.int64)
    shifts = np.array(list(product(range(2),repeat=8)),dtype=np.int64)
    total = 0
    for _ in range(100):
        B = rng.integers(2, size=(8,4))
        for i in range(4):
            B[2*i:2*i+2,i:] = 0
        base = (rng.integers(2,size=8)+x@rng.integers(2,size=(4,8))) % 2
        w = np.zeros((16,4),dtype=np.int64)
        for i in range(4):
            pair = (base[:,2*i:2*i+2]+w@B[2*i:2*i+2].T) % 2
            w[:,i] = pair[:,0]*pair[:,1]
        R = w @ B.T % 2
        T = ((x @ rng.integers(2,size=(4,8)))[:,None,:]+shifts[None,:,:]) % 2
        guessed = (base[:,None,:]+T) % 2
        wh = guessed[:,:,0::2]*guessed[:,:,1::2]
        actual = np.all(R[:,None,:] == T,axis=2)
        consistent = np.all((wh @ B.T) % 2 == T,axis=2)
        assert np.array_equal(actual,consistent)
        assert np.all(consistent.sum(axis=1) == 1)
        assert np.array_equal(wh[consistent],w)
        total += actual.size
    assert total == 409600
    print("Affine trace tests",total)


def pair_capacities():
    # a shared indices, b and c total hits in B, k shared hits in B.
    # Enumerate even some patterns that need not occur in a sampled host.
    cases = 0
    for a,b,c in product(range(5), range(3), range(3)):
        for k in range(min(a,b,c)+1):
            l, r = 9-b-a+k, 9-c-a+k
            if min(l,r) < 5:
                continue
            for i,j in product(range(5),repeat=2):
                if i+j > 6-a:
                    continue
                unavoidable = max(0, i-(l-5)) + max(0, j-(r-5))
                assert unavoidable <= 4
                cases += 1
    print("Pair capacity patterns", cases)


def ten_differences():
    # Two selected left rows, two right rows, and three unselected rows
    # seeing at most four of the free slots each. Each cube has 1024 corners.
    group = [p for p in permutations(range(5))
             if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2 == 0]
    idx = {p:i for i,p in enumerate(group)}
    mul = np.array([[idx[tuple(a[i] for i in b)] for b in group] for a in group])
    rng = np.random.default_rng(12804)
    bits = np.array(list(product(range(2),repeat=10)),dtype=np.int64)
    sign = 1-2*(bits.sum(axis=1)%2)
    order = [list(range(5*i,5*i+5)) for i in range(4)]
    order += [[0,7,11,18],[4,14,16],[1,6,12,17]]
    total = 0
    for p in (2,3,5):
        for trial in range(40):
            free = rng.integers(60,size=(20,2))
            y = []
            for slots in order:
                row = slots + [-1]*(9-len(slots))
                rng.shuffle(row)
                current = np.zeros(1024,dtype=np.int64)
                for k in row:
                    if k < 0:
                        value = int(rng.integers(60))
                    else:
                        column = 5*(k//10) + k%5
                        value = free[k,bits[:,column]]
                    current = mul[current,value]
                y.append(current)
            # Five-variable signed indicator differences with identity removed.
            D = []
            for j in range(4):
                face = slice(None,None,32) if j < 2 else slice(0,32)
                indicators = np.eye(60,dtype=np.int64)[y[j][face],1:]
                D.append(sign[face] @ indicators)
            left = sum(rng.integers(p,size=60)[v] for v in y)
            right = 0
            for i,j in combinations(range(len(y)),2):
                table = rng.integers(p,size=(60,60))
                left += table[y[i], y[j]]
                if i < 2 and 2 <= j < 4:
                    block = table[1:,1:] - table[1:,:1] - table[:1,1:] + table[0,0]
                    right += D[i] @ block @ D[j]
            assert (sign @ left - right) % p == 0
            total += 1
    print("Tenfold differences", total, "cube corners", total*len(sign))


def exponent_checks():
    r, u = F(5,7), F(4,7)
    assert 2 + 3*(u-1) == r
    assert 2*u - 1 - r == -F(4,7)
    assert u < r and r-u==F(1,7)
    assert 19*r - 14 == -F(3,7)
    assert F(7,2)*r == F(5,2)
    assert u > F(1,2)
    print("Exponent arithmetic passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    matrix_tests()
    graph_tests()
    trace_tests()
    pair_capacities()
    ten_differences()
    exponent_checks()
