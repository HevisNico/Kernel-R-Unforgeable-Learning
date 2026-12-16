# The first missing word of the walk decoder

**Research notes for review · 15–16 December 2026**

[First missing words, 14 pages](first-word.pdf) · [LaTeX source](first-word.tex) · [Finite checks](check_first_word.py) · [Expected output](results.txt) · [Lean estimates](../../../learning-manufacture/lean/ExposureWalk.lean)

[Short certificates, 11 pages](prefix.pdf) · [LaTeX source](prefix.tex) · [Finite checks](check_prefix.py) · [Expected output](prefix-results.txt)

These notes study [Theorem K in PR #100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2c2cdef5eeb1d082dc8aac43393e0ad7779775dd/papers/randomized-boolean-branching-programs/candidate-first/linear.tex#L27-L57), a proposed reduction for the candidate-first exposure problem in [PR #94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/94). Both notes pin their sources and can be read independently of either branch.

For a fixed error tolerance, K builds a circuit from $A-b$ bits to $A$ bits. Its image covers all tables failing a test. We fix its image to be exactly that set. Walks are ordered by rank step, then by the final hash. An invalid description returns the all-zero table, which already fails the first test. Page 2 of the first note specifies the bit conventions.

## How precisely can we locate the first nonzero bit?

The [second note](prefix.pdf) studies the same full decoder. Let $S_0$ be the greatest number of initial records through which the all-zero prefix admits a missing extension. Define $S_{\rm all}$ by requiring an extension for every prefix of that length. At fixed error and sufficiently large $n$,

$$
0\le S_0-S_{\rm all}\le\lceil\log_2 n\rceil+1.
$$

A return path from the last prescribed vertex to the origin lets us copy the rest of a passing first walk. Up to the join, the all-zero reference already hit every test at every record.

The two stopping points can also be estimated without knowing a passing walk. A certificate adds the hit counts of several tests and checks whether even the cheapest choice of vertex at each record would cost too much. Keep the list length at most $T=(\log n)^{1+o(1)}$ as specified on page 5. Let $s_{\rm c}$ be the last trial value for which no such list proves failure. With $L$ the maximum rank step count, $\eta$ the first threshold and $d=\log_2(2/\eta)$,

$$
\lfloor(1-\lambda)s_{\rm c}\rfloor\le S_{\rm all}\le S_0\le s_{\rm c},\qquad \lambda=L^{-118/d+o(1)}.
$$

- **From lists to walks, pp. 4–8.** If the updates cannot produce a certificate, they give distributions over vertices. Replace increasing fractions by the uniform law, then route between chosen targets. This pays for the moves that the certificate ignored.
- **Complexity, p. 9.** A deterministic algorithm computes the bounds and an extendible initial piece in polynomial space and time $2^{o(n/(\log n)^C)}$ for every fixed $C>0$. An estimate to relative error $O_\varepsilon(\lambda)$ uses $O(\log L)$ queries to a single tally language in NP. Ruling out all polynomial-time estimates at that precision would imply both $\mathrm E\ne\mathrm{NE}$ and $P\ne NP$.
- **Limit, p. 10.** Changing only the bad sets can leave an additive gap of $\Omega(n^{1/3})$ even with unbounded lists. The example uses the same graph, face labels, deadlines and density bound. It gives no such lower bound for K's partition tests.

The logarithmic bound compares the two true stopping points. It gives no logarithmic accuracy guarantee for computing either one. These are asymptotic statements with very large constants. The deterministic algorithm stops before the end of the first walk. The polynomial-time question for the complete word remains open.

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
python3 -B check_prefix.py | diff -u prefix-results.txt -
~~~

The first script uses exact rational inequalities and counts labelled paths on the lazy Margulis graph. It compares all codes and both minima for 64 small pairs of dependent walks, verifies that 945 escapes after dropping one test lie in the original images, checks a finite version of the face average, and tests the reserved branch on all 65,536 relations on two plus two bits. The small examples do not instantiate K at its asymptotic threshold.

The second script checks the aggregate bound against exhaustive continuations, exercises both weight updates and routes to explicit target vertices. It tests the return to the origin for 4,096 arbitrary three-record prefixes and checks three examples of the gap for modified bad sets.

For both PDFs, use XeLaTeX with Noto Serif, Open Sans, DejaVu Sans Mono and Latin Modern Math.

~~~sh
xelatex -interaction=nonstopmode -halt-on-error first-word.tex
xelatex -interaction=nonstopmode -halt-on-error first-word.tex
xelatex -interaction=nonstopmode -halt-on-error prefix.tex
xelatex -interaction=nonstopmode -halt-on-error prefix.tex
~~~

From the repository root, use the Lean toolchain pinned in the project.

~~~sh
cd learning-manufacture/lean
lake build ExposureWalk
lake build
lake env lean Audit.lean
~~~

The module proves the inner-product update, the scalar moment invariant and three exponential inequalities from explicit hypotheses. The namespace `ExposureWalk.Deadline` also proves soundness of the list obstruction, the implication from a regret bound to the certificate inequality, two update bounds and the normalized inequality for partially replaced visits. The module does not verify the Margulis eigenvalue input, instantiate K, compile the circuits or prove the complexity consequences. The connection to walk probabilities and the reductions are paper arguments.
