# The first missing word of the walk decoder

**Research note for review · 15 December 2026**

[Paper, 14 pages](first-word.pdf) · [LaTeX source](first-word.tex) · [Finite checks](check_first_word.py) · [Expected output](results.txt) · [Lean estimates](../../../learning-manufacture/lean/ExposureWalk.lean)

This note studies [Theorem K in PR #100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2c2cdef5eeb1d082dc8aac43393e0ad7779775dd/papers/randomized-boolean-branching-programs/candidate-first/linear.tex#L27-L57), a proposed reduction for the candidate-first exposure problem in [PR #94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/94). The paper pins the source revision so it can be read independently of either branch.

For a fixed error tolerance, K builds a circuit from $A-b$ bits to $A$ bits. Its image covers all tables failing a test. We fix its image to be exactly that set. Walks are ordered by rank step, then by the final hash. An invalid description returns the all-zero table, which already fails the first test. Page 2 specifies the bit conventions.

## What can be determined before solving the search problem?

Let $L$ be the maximum number of rank steps across the middle lengths. For the full schedule, $L=\Theta_\varepsilon(1+\log\log\log n)$ and $b=\Theta_\varepsilon(n/L^4)$.

- **First nonzero bit.** The first missing word has $\Theta_\varepsilon(n/L^2)$ leading zeros. Page 6 gives two bounds in terms of actual walk lengths. Page 10 gives a further upper bound by averaging over faces.
- **Limit on compression.** A whole subcube with $O_\varepsilon(n/L^2)$ fixed coordinates is already flagged. No decoder covering those same tables in that representation can have a linear difference between output and input lengths.
- **Preserving the first word.** Delete known zero prefixes of each walk, including a linear number of bits from the final walk. A shorter decoder retains the input saving $b$. Reinserting the zeros in its first missing word gives the original first missing word.
- **Finding any missing word.** A separate decoder has at most $A/64$ output bits and retains saving $b$. Five free four-bit labels per interval suffice, in arbitrary positions. Every missing word lifts. This restriction may remove the original lexicographic minimum.

Both decoders still need a missing-word algorithm. The results are conditional on the schedule, density, computability and counting properties specified on pages 2–3. No algorithm here achieves deterministic polynomial-time setup.

## A different route to the same exposure guarantee

Page 13 assumes the first case of [Theorem M](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/008ee97b820757c3cc9b8987a44eef8f90371244/papers/randomized-boolean-branching-programs/candidate-first/slots.tex#L28-L45), added to PR #100 after the revision used on pages 1–12. For a sufficiently small fixed $\delta>0$, use M for $k<\delta n$ and retain K's tests for the remaining lengths. This gives another search with at most $A/64$ output bits and a linear saving. **Every output string lifts to a table inside the original image of K.** Each missing word of the new decoder meets the exposure target with this combined evaluation rule.

To see why, hold the first walk at the origin for a linear number of records. This forces an omitted test to flag. The retained tests have linear hit budgets. Spending up to one fortieth of each budget still leaves enough room for the five-label estimate. The two sets of solutions are disjoint in the very same table coordinates. Neither selector is known here to run in deterministic polynomial time.

## Why the first word depends on the circuit

Under $P=NP$ an extendible prefix can be recognized in polynomial time, so one can compute the first word bit by bit. The converse implication for hardness is precise. A proof that this fixed unary sequence is outside FP would separate P from NP.

The circuit convention matters. Page 12 changes only a reserved input branch of a padded decoder. It retains all original flagged tables and adds at most a $2^{-2b-2}$ fraction of outputs. A designated bit of the modified minimum then answers an arbitrary two-block quantified question for a varying public instance. This gives no hardness claim for the original decoder.

## Reproduction

From this directory, use Python 3.10 or later with assertions enabled.

~~~sh
python3 -B check_first_word.py | diff -u results.txt -
~~~

The script uses exact rational inequalities and counts labelled paths on the lazy Margulis graph. It compares all codes and both minima for 64 small pairs of dependent walks, verifies that 945 escapes after dropping one test lie in the original images, checks a finite version of the face average, and tests the reserved branch on all 65,536 relations on two plus two bits. The small examples do not instantiate K at its asymptotic threshold.

For the PDF, use XeLaTeX with Noto Serif, Open Sans, DejaVu Sans Mono and Latin Modern Math.

~~~sh
xelatex -interaction=nonstopmode -halt-on-error first-word.tex
xelatex -interaction=nonstopmode -halt-on-error first-word.tex
~~~

From the repository root, use the Lean toolchain pinned in the project.

~~~sh
cd learning-manufacture/lean
lake build ExposureWalk
lake build
lake env lean Audit.lean
~~~

The module proves the inner-product update, the scalar moment invariant and three exponential inequalities from explicit hypotheses. It does not verify the Margulis eigenvalue input, instantiate K, compile the circuits or prove the complexity consequences. The connection to walk probabilities and the reductions are paper arguments.
