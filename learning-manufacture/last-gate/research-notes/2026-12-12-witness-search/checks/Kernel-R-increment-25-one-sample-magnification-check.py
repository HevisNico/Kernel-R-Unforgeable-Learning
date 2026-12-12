"""Finite check of the one-sample + witness-verification argument.
No circuit lower bound, no polynomial-time general search claim.
The sample witness is found by exhaustive enumeration in this tiny example.
Requires Python 3 and NumPy.
"""
import itertools
import json
import math
from pathlib import Path
import numpy as np

Q = 60
EPS = 0.1
ETA = EPS / 2
N = 2
KAPPA = 12
M = 2 ** KAPPA
SEED = 251225


def even(p):
    return sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0


G = [p for p in itertools.permutations(range(5)) if even(p)]
index = {p: i for i, p in enumerate(G)}
identity = index[tuple(range(5))]
assert len(G) == Q
mul = np.array([[index[tuple(a[b[i]] for i in range(5))] for b in G] for a in G], dtype=np.uint8)
seeds = np.array(list(itertools.product(range(Q), repeat=N)), dtype=np.uint8)

# All ordered words of length KAPPA in N letters, with repetitions allowed.
# Parent prefixes are extended by each possible next letter.
words = np.full((len(seeds), 1), identity, dtype=np.uint8)
for _ in range(KAPPA):
    words = mul[words[:, :, None], seeds[:, None, :]].reshape(len(seeds), -1)
assert words.shape == (Q ** N, M)

# Independently check block precomputation for the complete word family.
r = KAPPA // 2
blocks = np.full((len(seeds), 1), identity, dtype=np.uint8)
for _ in range(r):
    blocks = mul[blocks[:, :, None], seeds[:, None, :]].reshape(len(seeds), -1)
from_blocks = mul[blocks[:, :, None], blocks[:, None, :]].reshape(len(seeds), -1)
assert np.array_equal(from_blocks, words)

rng = np.random.default_rng(SEED)
t = math.ceil((2 * N * math.log(Q) + 1) / ETA)
sample = rng.integers(M, size=t)
# Group by exact sample signatures.  Check every pair within a signature class.
signatures = {}
for i in range(len(seeds)):
    signatures.setdefault(words[i, sample].tobytes(), []).append(i)
max_same_sample_distance = 0
pairs_checked = 0
for ids in signatures.values():
    for i, a in enumerate(ids):
        if i:
            ds = np.count_nonzero(words[ids[:i]] != words[a], axis=1)
            pairs_checked += i
            max_same_sample_distance = max(max_same_sample_distance, int(ds.max()))
assert max_same_sample_distance < ETA * M

# Check the algebraic one-replacement criterion on this complete word family.
# Full-word equality must coincide with equality on the all-zero word and
# the KAPPA words with exactly one occurrence of variable 1.
probe = [0] + [1 << i for i in range(KAPPA)]
probe_classes = {}
for i in range(len(seeds)):
    p = words[i, probe].tobytes()
    sig = words[i, sample].tobytes()
    if p in probe_classes:
        assert probe_classes[p] == sig
    else:
        probe_classes[p] = sig
assert len(probe_classes) == len(signatures)


def decide(y):
    choices = signatures.get(y[sample].tobytes(), [])
    if not choices:
        return False, None, False
    candidate = choices[0]
    distance = int(np.count_nonzero(words[candidate] != y))
    return distance < ETA * M, distance, True


yes_count = 0
no_count = 0
no_with_satisfiable_sample = 0
minimum_no_distance = M
results = []
unused = np.setdiff1d(np.arange(M), np.unique(sample))
for _ in range(12):
    y = words[int(rng.integers(len(seeds)))].copy()
    accept, d, has_sample = decide(y)
    assert accept and has_sample
    yes_count += 1
    results.append({'type': 'YES', 'accepted': accept, 'sample_witness_distance': d})

    # Keep the entire sample unchanged, corrupt many other coordinates.
    y_no = y.copy()
    changed = rng.choice(unused, size=M // 3, replace=False)
    y_no[changed] = (y_no[changed].astype(np.int64) + rng.integers(1, Q, size=len(changed))) % Q
    min_distance = int(np.count_nonzero(words != y_no, axis=1).min())
    assert min_distance >= EPS * M
    accept, d, has_sample = decide(y_no)
    assert not accept and has_sample
    no_count += 1
    no_with_satisfiable_sample += int(has_sample)
    minimum_no_distance = min(minimum_no_distance, min_distance)
    results.append({'type': 'far NO', 'accepted': accept, 'sample_satisfiable': has_sample,
                    'distance_to_image': min_distance, 'sample_witness_distance': d})

out = {'seed': SEED, 'group_order': Q, 'hidden_letters': N, 'arity': KAPPA,
       'public_outputs': M, 'sample_draws': t, 'distinct_sample_positions': len(np.unique(sample)),
       'epsilon': EPS, 'eta': ETA, 'seed_assignments': len(seeds), 'sample_signature_classes': len(signatures),
       'same_signature_pairs_checked': pairs_checked, 'max_same_signature_distance': max_same_sample_distance,
       'yes_accepted': yes_count, 'far_no_rejected': no_count,
       'far_no_with_satisfiable_sample': no_with_satisfiable_sample,
       'minimum_no_distance': minimum_no_distance, 'block_factorization_verified': True, 'one_replacement_classes': len(probe_classes),
       'results': results}
path = Path(__file__).with_name('Kernel-R-increment-25-one-sample-magnification-results.json')
path.write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({k:v for k,v in out.items() if k != 'results'}, indent=2))
