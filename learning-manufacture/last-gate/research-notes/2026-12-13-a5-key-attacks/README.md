# The A5 labelling as a key: two classical attacks

*Research note for review · 13 December 2026. No claim of P = NP, P ≠ NP or NP ⊄ P/poly.*

This note reads the host map of [HOST-MAP.md](../../HOST-MAP.md) as a one-way key and starts the
security study that Barak, Brakerski, Komargodski and Kothari explicitly left open for their
block-local candidate ([ECCC TR17-060](https://eccc.weizmann.ac.il/report/2017/060), §6: "A more
extensive study of algebraic attacks against this predicate is needed [...] we leave such study for
future work"). The key here is the linear-stretch, regular-host variant: public host `H`
(`m = 4n/3` ordered triples, every vertex in four triples) and public outputs `y = F_H(z)`,
secret labelling `z in A5^n`. Recovering `z` is forging a past for the public state
(`ImageBridge.lean`).

**What this note settles.** Nothing yet. It records a finite, reproducible run of **one** of the two
attacks BBKK name — the algebraic (Gröbner) attack — and reports its growth. The **second**
attack they name, the low-index-subgroup / coset-enumeration attack, is **not run here** and stays
open. So the key is neither confirmed nor broken by this note.

## The group model

`A5` is used as `SL2(F4)` (order 60), acting on the five points of the projective line over `F4`.
Each label is a `2x2` matrix of determinant one; in characteristic two the inverse is the
adjugate, which is linear. The solvable control is `SL2(F2) = S3` acting on three points. Both
models, the faithful action, and the homomorphism law are checked in `keylib.py`
(`python3 keylib.py`).

## The algebraic attack (`alg_attack.py`)

Each constraint `Z_u Z_v Z_w = Y` is written as twelve quadratic equations over `F_q` in the
matrix entries, together with the determinant-one relations and the field equations
`x^q = x`. The ideal is solved with Singular (`std`, degree-reverse-lexicographic order,
`option(prot)`). For each key we record the running time, the degree at which the last new basis
element appears, the number of solutions (`vdim`), and whether the secret is a zero of the basis.

**Measured, random linear hosts of degree four, `q = 4` (the key):**

| n | keys | outcome | time |
|---|---|---|---|
| 6 | 2 | unique solution = secret | ~6 ms |
| 9 | 2 | unique solution = secret | 0.35–0.42 s |
| 12 | see `logs/` | reaches the `std` time limit | > 400 s |

The solver returns `vdim = 1` wherever it finishes: the planted witness is the only zero, which
agrees with the uniqueness statement of HOST-MAP §1.13. The running time multiplies by about 60
from `n = 6` to `n = 9`, then by more than three orders of magnitude to `n = 12`, where `std` does
not finish inside the limit. The last new basis element still appears at a low degree (4) when the
run is cut off, so the cost is in the number of pairs at that degree, not in a growing solving
degree — consistent with, but far from proving, exponential cost.

**Caveats, so this is not over-read.**

- Three sizes and a handful of keys are a probe, not a law. No exponent is fitted.
- A single term order and solver (Singular `std`). A dedicated `F4` or `msolve` run, or a different
  order, could behave differently.
- The `x^q = x` field equations make the ideal zero-dimensional but add `4n` generators; a leaner
  modelling might change the degree profile.
- The solvable twin `S3` (`q = 2`) is the control that should fall where `A5` stands; its larger
  sizes are not yet run to completion here.

## The second attack, not run

BBKK also point to "non-trivial algorithms in the group-theoretic setting (such as the low index
subgroup algorithm)". Writing `z` by coset enumeration against the projective action of `A5` is the
natural second attack and the one that must be tried before any security claim. It is **not** in
this note. Until it is run, "survives the known algebraic attacks" is the most that the data above
could ever support, and even that needs the larger-`n` and twin runs finished.

## Honest grade

Unchanged from the thread: were the key to survive both attacks, it would be a **one-way** key
(commitment, identification, one-time Lamport signatures, a generator), not public-key encryption.
That is "solid", not "revolutionary". This note is a start on the first of the two tests, nothing
more.

## Reproduce

```sh
# Singular required (apt-get install singular); numpy for keylib self-test.
python3 keylib.py                       # model and host self-test
python3 alg_attack.py 4 4 6,9,12 2 400  # key: q=4, degree 4, sizes, 2 keys each, 400 s limit
python3 alg_attack.py 2 4 6,9,12 2 400  # solvable twin S3 control
# optional hybrid: give the attacker the first g labels
python3 alg_attack.py 4 4 12,15 2 400 4
```

Logs are appended under `logs/`.
