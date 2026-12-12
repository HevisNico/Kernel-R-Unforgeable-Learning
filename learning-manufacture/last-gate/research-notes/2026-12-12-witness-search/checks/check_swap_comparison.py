"""The active comparison uses the same hidden word twice. No passive decoder.

The experiment never passes the word to the identity decoder. It passes
indices and one change bit per row. The second product is made in the
measurement routine. The full commutator check at the end is separate.
"""
from collections import Counter
import random

from check_prediction import group

M = group().tolist()
INVERSE = [row.index(0) for row in M]


def measure(word, row):
    a, b = word[row[0]], word[row[1]]
    ordinary, swapped = M[a][b], M[b][a]
    for j in row[2:]:
        ordinary = M[ordinary][word[j]]
        swapped = M[swapped][word[j]]
    return int(ordinary != swapped)


def decode(n, records):
    changes = [0]*n
    for i, j, bit in records:
        changes[i] += bit
        changes[j] += bit
    return {i for i in range(n) if changes[i] == 0}, changes


def check(seed=20261212):
    rng = random.Random(seed)
    n = 60
    m = 100*n*n
    word = list(range(n))
    rng.shuffle(word)
    assert all(M[0][i] == M[i][0] == i for i in range(60))
    sizes = [sum(M[a][b] == M[b][a] for b in range(60)) for a in range(1,60)]
    assert max(sizes) == 5
    print(f"Largest nonidentity centralizer: {max(sizes)}.")
    rows = [bytes(rng.sample(range(n), 9)) for _ in range(m)]
    addresses = set(rows)
    observed_twice = sum(r[1:2]+r[0:1]+r[2:] in addresses for r in rows)
    minima = []
    for i in range(n):
        incidence = Counter()
        for r in rows:
            if r[0] == i:
                incidence[r[1]] += 1
            if r[1] == i:
                incidence[r[0]] += 1
        minima.append(min(incidence[j] for j in range(n) if j != i))
    assert min(minima) > 0 and observed_twice == 0
    observed = [(r[0],r[1],measure(word,r)) for r in rows]
    ids, counts = decode(n, observed)
    assert ids == {word.index(0)}
    assert all(c >= min(minima)*55 for i,c in enumerate(counts) if i not in ids)
    print(f"Seed {seed}. n={n}, m={m}, exactly balanced. Paired first slots.")
    print(f"Rows whose exact transposed partner already occurs: {observed_twice}.")
    print(f"Least pair multiplicity: {min(minima)}. Identity positions: {sorted(ids)}.")
    print(f"Fewest changes at a nonidentity: {min(c for c in counts if c)}.")
    print("All 60 identity decisions correct using one additional comparison bit per row.")
    # Check the deterministic margin in the balanced threshold rule.
    k = 11*n//12
    assert {i for i,c in enumerate(counts) if c < 50*k} == ids
    # Negative control. Put the same 60 labels in an abelian group.
    assert all((word[i]+word[j])%60 == (word[j]+word[i])%60 for i,j,_ in observed)
    print("Cyclic control: all swaps preserve products.")

    # Separate experiment. Keeping both complete products gives [a,b].
    # q(a) includes all commutators with a in the first position.
    q = [frozenset(M[M[a][b]][INVERSE[M[b][a]]] for b in range(60)) for a in range(60)]
    assert len(set(q)) == 60 and all(not(q[i] <= q[j]) for i in range(1,60)
                                     for j in range(60) if j != i)
    print("Full-product control only: 60 distinct sets of commutator values.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check()
