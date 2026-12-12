# The A5 labelling as a key: two classical attacks

*Research note for review · 13 December 2026. No claim of P = NP, P ≠ NP or NP ⊄ P/poly.*

This note reads the host map of [HOST-MAP.md](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d3573af57224a9e1c34fef7560fb06b563c950b5/learning-manufacture/last-gate/HOST-MAP.md) as a one-way key and starts the
security study that Barak, Brakerski, Komargodski and Kothari explicitly left open for their
block-local candidate ([ECCC TR17-060](https://eccc.weizmann.ac.il/report/2017/060), §6: "A more
extensive study of algebraic attacks against this predicate is needed [...] we leave such study for
future work"). The key here is the linear-stretch, regular-host variant: public host `H`
(`m = 4n/3` ordered triples, every vertex in four triples) and public outputs `y = F_H(z)`,
secret labelling `z in A5^n`. Recovering `z` is forging a past for the public state
(`ImageBridge.lean`).

**What the measurements settle.** The Gröbner run reaches its time limit at size 12.
[An independent count](six-readers/README.md#1-what-changed-after-checking-pr-65)
finds exactly one solution in each of the six published experiments, including both timeouts.
The cost on large random hosts and the low-index subgroup experiment remain open.

[Six readers of one private history](six-readers/README.md) studies a separate distribution
experiment. It keeps the degree and ordered products, chooses a structured host and relies
on private observations and a trusted issuer. A reader can recover the sampled history
even though the public products admit many histories.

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

**Singular measurements for degree four and `q = 4`**

| n | Host rule in the driver | Keys | Singular result | Time |
|---|---|---:|---|---|
| 6 | simple | 2 | unique solution = secret | ~6 ms |
| 9 | simple | 2 | unique solution = secret | 0.35–0.42 s |
| 12 | linear | 2 | time limit reached | 400 s |

The [driver](alg_attack.py) enables linearity only at `n >= 12`. The four smaller
fixtures reuse vertex pairs. A linear degree-four host would need eight distinct
neighbours at each vertex. Both the size and the sampling rule change at the last step.

Where Singular finishes it reports `vdim = 1`. The [original log](logs/alg_q4_d4.jsonl)
also records a last new element of degree four at both timeouts. Neither observation
determines the asymptotic cost. The term order, solver and added field equations
can affect the time.

## A finite check by propagation

For each size-12 fixture three positions suffice for the propagation rule in HOST-MAP §1.8.
Trying all $60^3=216{,}000$ assignments to these positions and checking the remaining
products gives a single solution in each case. The [counts](six-readers/pr65-results.txt)
also include the six corresponding `S3` controls. One of those has three solutions.

Run `python3 -B six-readers/pr65_control.py keylib.py` with NumPy to repeat the counts.
This check uses the published seeds to regenerate the inputs. Only the public products
and host enter the count, together with the fixed group tables.

## What remains open

The second approach proposed by BBKK uses low-index subgroups. The finite counts above
do not test coset enumeration against the projective action. One-wayness on large random
hosts remains a conjecture. No claim about public-key encryption follows from these runs.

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
