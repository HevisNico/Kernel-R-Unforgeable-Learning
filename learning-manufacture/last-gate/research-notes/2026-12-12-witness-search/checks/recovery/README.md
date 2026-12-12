# Kernel R · Public recovery and pivot survival

Read [Public recovery and pivot survival](../../public-recovery-and-pivot-survival.md) and [Seven private positions](../../seven-private-positions.md). Both are proposed arguments for independent review. This directory also contains the [5,272-clause fixture](guard.cnf). Run the commands below from this directory.

## What to check first

1. Sections 2–5 recover the selector in two classes of examples from PR 63. Section 6 constructs a barrier to fixed-size local affine extraction. The executable has an explicit inconclusive outcome.
2. Sections 7–15 propose a transfer theorem on the actual identity pivot of PR 61. The exponent tradeoffs, advance choice of row families and fixed-cylinder condition matter. The integer representation is simultaneous over all moduli for the covered raw columns.
3. Sections 16–18 give a two-scale estimate for the original fixed switch and a separate batch bound for a modified switch. Neither rank condition suffices for loss. The estimates leave the unrestricted problem open.

## Reproduce the results

Use Python 3.10 or later with assertions enabled. No third-party package, network connection or supplied witness is needed. The reference environment used Python 3.12.16. Run from this directory.

```sh
python3 run_checks.py
python3 public_recovery.py guard.cnf
python3 make_example.py cube > signed-cube.cnf
python3 public_recovery.py signed-cube.cnf --mode flow
```

The generator and the solver are separate. The solver imports only the standard library and `block_projection.py`. The generator and tests import the PR 63 reference file. The four selector variables are 1 through 4 in little-endian order. All other variables can be renamed and complemented. Use conventional DIMACS clauses of width at most three, terminated by zero.

| Generator argument | Clauses | Unique live index by construction | Expected result |
| --- | ---: | ---: | --- |
| `guard` | 5,272 | 15 | Delete 0, rank 14 |
| `linear` | 31,312 | 15 | Delete 0, rank 14 |
| `ring` | 55,936 | 15 | Delete 0, rank 14 |
| `cube` | 290,136 | 9 | Delete 0, rank 14 |
| `limit` | 92,872 | 15 | Inconclusive, no deletion by the original solver |

The [selector certificate](../../selector-certificate.md) gives a separate answer on `limit`. Run `python3 -B selector/check.py` here to regenerate the formula, construct the certificate and verify selector 15. The original solver still runs as the control.

The output `candidates` is a necessary set. The program makes no claim that any surviving point extends to a satisfying assignment. The dependence and gate tables are 16-bit integers. Bit number $i$ describes selector $i$, starting at bit zero. When exactly one candidate remains, the dependence is checked to have zero binary quadratic moment sum and to exclude that candidate.

To see where each round helps, generate a file with `python3 make_example.py ring > ring.cnf`. Compare `python3 public_recovery.py ring.cnf --mode leaves` with `python3 public_recovery.py ring.cnf --mode project`. The former leaves all 16 candidates. The latter verifies every two-bit boundary assignment and recovers 15. Use `--mode pairs` for the first projection test alone. The mode `auto` first tries the flow recognizer, then projection if needed.

## Finite evidence

| Program | Reference transcript | Checks |
| --- | --- | --- |
| [check_seven_positions.py](check_seven_positions.py) | [seven_results.txt](seven_results.txt) | Three-coordinate projections, joint marginals and two exponent profiles |
| [test_public.py](test_public.py) | [public_results.txt](public_results.txt) | GUARD, arbitrary small CNFs, signed flows and independent moment sums |
| [test_linear.py](test_linear.py) | [linear_results.txt](linear_results.txt) | Linear wrappers, two branching routines, exact small truth tables, the failure case |
| [check_forest.py](check_forest.py) | [forest_results.txt](forest_results.txt) | Integer marginals, noncommutative products, active rows, exponents, XOR truncation |
| [check_pairs.py](check_pairs.py) | [paired_results.txt](paired_results.txt) | All separator pairs for the original switch and every position and letter pair for the new involution |

The sixth [test](selector/check.py) checks a model and refutation on the limit fixture, all 16 signed variants, three overlays, six corrupted certificates and 500 small formulas. Its [transcript](selector/results.txt) is compared by the recovery runner.

The two-step word test varies the second correction across the first slice. It does not enumerate every pair of slice points. The all-pairs statement about the weighted marginals follows by composition. The scripts check finite identities and instances. The asymptotic host estimates, inversion argument and implications for trace classes require mathematical review.

## Pinned sources

- [PR 63](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/63) at `fefa5520f45de52e813e7aaa93bd3a5a25689816`. See [C, choosing a dependence](<https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fefa5520f45de52e813e7aaa93bd3a5a25689816/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/public-choice.md>), the [sixteen-prefix criterion](<https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fefa5520f45de52e813e7aaa93bd3a5a25689816/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md>) and [reference generator](<https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fefa5520f45de52e813e7aaa93bd3a5a25689816/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/kernel_r_public_choice.py>).
- [PR 61](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/61) at `18e68b632a9736e1a07ba6f54d807b65cf253070`. See [B, batch interactions](<https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/18e68b632a9736e1a07ba6f54d807b65cf253070/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/polynomial-batch-interaction.md>), [P, paired products](<https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/18e68b632a9736e1a07ba6f54d807b65cf253070/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/paired-products.md>), [switching hidden letters](<https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/18e68b632a9736e1a07ba6f54d807b65cf253070/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/switching-the-hidden-letters.md>) and [F, finite lists](<https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/18e68b632a9736e1a07ba6f54d807b65cf253070/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/finite-lists.md>).
- [S, earlier seven-position note](../../seven-private-positions.md) and its finite checks are included for context. The new paper contains the proofs it uses.
- [upstream63.py](upstream63.py) is the PR 63 reference file, copied without edits under the [upstream MIT license](UPSTREAM-LICENSE.txt). Its SHA-256 digest is `a6543e66ffc377e643c0bd7f8af60927ec987f3df0f4550300cd89545b8092ca`.

The local reference generator makes these tests independent of the checkout of PR #63. The runner also regenerates the guard fixture before comparing the six transcripts. The solver never imports the reference generator.
