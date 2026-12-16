# Finding any missing word of the walk decoder

**Research notes for review · 15–16 December 2026**

[Start here · Finding any missing word, 10 pages](any-word.pdf) · [LaTeX source](any-word.tex) · [Finite checks](check_locality.py) · [Expected output](locality-results.txt)

The goal in [PR #94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/94) is uniform polynomial-time setup at optimal output length. Under [Theorem K of PR #100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2c2cdef5eeb1d082dc8aac43393e0ad7779775dd/papers/randomized-boolean-branching-programs/candidate-first/linear.tex#L27-L57), any table passing the tests suffices. We study which circuits have to be avoided to find one. The selector for K remains open.

## What makes the search special?

For fixed past walks and one named test, a deterministic branching program of polynomial width reads the current walk once. Its state is a vertex, a capped hit count and any partial label. A small fraction of words flag. This lets us split a computation into blocks and route their variable-length path indices through a sparse graph.

- **K's indexing rule, p. 2.** With invalid indices sent to zero, one copied bit has locality and degree over $\mathbb F_2$ both $\Theta_\varepsilon(n)$. This requires depth $\Omega(\log n)$ at fan-in two. The argument depends on the invalid-index convention.
- **New covering circuits, pp. 3–7.** Solve one avoidance instance at a time with the earlier answers fixed. Each circuit takes $a-b$ bits to $a$ bits, where $b$ is K's original saving. All output lengths together are at most $A/64$. Every flagging word is covered. Extra outputs are safe because we can use any missing word.
- **Locality and degree.** Fewer than $a/3000$ shared input positions contain the test name and the choice of length. Outside this set, each output depends on a fixed set of at most $(\log n)^{1+o(1)}$ inputs. This also bounds the degree after any fixing of the shared inputs. The shared set can have linear size.
- **Depth, p. 8.** If the depth of the test computation is $d_{\rm test}$, the remaining decoding uses depth $O_\varepsilon((a/b)\log^2 n)$ at fan-in two. In the restricted range $k\ge\delta n$ with its own saving, locality outside the shared set is $O_{\varepsilon,\delta}(\log n)$ and the entire first query admits polynomial-size constant-depth threshold circuits. The full range and the later steps have different guarantees.

**The unresolved step is to avoid the union over test names.** Separate answers for each name need not agree. Page 9 compares the actual parameters with algorithms for bounded locality and large stretch. A constant-depth threshold circuit can still depend on many inputs. The first query uses one free set to generate all its tests, which gives a specific target for further work.

## Supporting notes on the same decoder

[First missing words, 14 pages](first-word.pdf) · [LaTeX source](first-word.tex) · [Finite checks](check_first_word.py) · [Expected output](results.txt) · [Lean estimates](../../../learning-manufacture/lean/ExposureWalk.lean)

[Short certificates, 11 pages](prefix.pdf) · [LaTeX source](prefix.tex) · [Finite checks](check_prefix.py) · [Expected output](prefix-results.txt)

[Finding overloaded faces, 19 pages](faces.pdf) · [LaTeX source](faces.tex) · [Finite checks](check_faces.py) · [Expected output](faces-results.txt)

For a fixed error tolerance, K builds a circuit from $A-b$ bits to $A$ bits. Its image covers all tables failing a test. We fix its image to be exactly that set. Walks are ordered by rank step, then by the final hash. An invalid description returns the all-zero table, which already fails the first test. Page 2 of the first note specifies the bit conventions.

## Can we find the violated face on page 9?

The [third note](faces.pdf) studies the separation step in the [second note](prefix.pdf). A face is a choice of $k$ free coordinates. Its load is the total probability of the seeds failing any of the nested partition tests on that face. Equation (3) asks us to find a face whose load is too large, or to certify that none exists.

**A uniform obstruction for the original K, pp. 14–18.** Set $k=\lceil n^{1/3}\rceil$, $j_0=\log_2 B_0$ for the coarsest block count and $\gamma=2^{-2(2j_0+17)^2}$. This length has a shortest deadline $P_*$. Given *any* rational distribution on seeds and any injective placement of the coordinates, we can construct in deterministic polynomial time a face of load at least $\gamma$. This answers the search question whenever the residual threshold is below $\gamma$ at this length. Repeated halving gives a single list of $O_\varepsilon(\log n)$ faces on which every seed fails at least a $\gamma/2$ fraction.

The first bit of each cubic is a binary quadratic or affine function. A rank calculation finds directions on which many quadratic forms have a prescribed rank defect. A correlation estimate keeps the bias visible on the actual coordinates, even if they contain no large flat. Affine functions admit a separate argument using cosets. The constants are extremely small and all statements are asymptotic.

**A comparison with another decoder, pp. 7–14.** At each shortest deadline throw independent uniform labels on the coordinates and compute the joint failure probability by a tree recursion. Let $\tau$ be the largest of these probabilities. For $D=\lceil\log_2 n\rceil$, the new decoder $K'$ replaces the first partition seed by a $12D$-bit sampler. It uses a hash into buckets, a short walk on cubic seeds and a common cubic shift. At fixed error for all sufficiently large $n$,

$$
\frac{S_0(K)}{P_*}<\frac{\eta-\gamma}{1-\gamma},
\qquad
\left|\frac{S_0(K')}{P_*}-\frac{\eta-\tau}{1-\tau}\right|\le \frac{4}{\lfloor D^{1/200}\rfloor},
\qquad
S_0(K')-S_0(K)\ge\gamma P_*/4 .
$$

This estimates the first nonzero bit of $K'$ in deterministic polynomial time. With more slack we can also delete a zero prefix within $O_\varepsilon(P_*/L)$ records of its maximum, recompiling with the same input saving $b$. The two images are different constructions. The transfer to the exposure problem uses the hypotheses of Theorem K.

**Other sufficient tests for K, pp. 2–6.** A counting algorithm handles all nested levels at once. If the mean load exceeds the threshold, deciding one coordinate at a time gives a witness. For early lengths and the usual binary placement there is also an exact algorithm when the first-bit signs on a full affine hyperplane have at most $k/(2^{16}B_0^2D)$ nonconstant classes up to sign.

The remaining question is to handle the distributions generated by the updates in the second note near the unknown optimum for K. The common list gives a one-sided bound. Neither construction gives polynomial-time selection of the full word.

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
- **Complexity, p. 9.** A deterministic algorithm computes the bounds and an extendible initial piece in polynomial space and time $2^{o(n/(\log n)^C)}$ for every fixed $C>0$. An estimate to relative error $O_\varepsilon(\lambda)$ uses $O(\log L)$ queries to a single tally language in NP.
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

The circuit convention matters. Page 12 changes only a reserved input branch of a padded decoder. It retains all original flagged tables and adds at most a $2^{-2b-2}$ fraction of outputs. A designated bit of the modified minimum then answers an arbitrary two-block quantified question for a varying public instance. This gives no hardness claim for the original decoder.

## Reproduction

From this directory, use Python 3.10 or later with assertions enabled.

~~~sh
python3 -B check_first_word.py | diff -u results.txt -
python3 -B check_prefix.py | diff -u prefix-results.txt -
python3 -B check_faces.py | diff -u faces-results.txt -
python3 -B check_locality.py | diff -u locality-results.txt -
~~~

The first script uses exact rational inequalities and counts labelled paths on the lazy Margulis graph. It compares all codes and both minima for 64 small pairs of dependent walks, verifies that 945 escapes after dropping one test lie in the original images, checks a finite version of the face average, and tests the reserved branch on all 65,536 relations on two plus two bits. The small examples do not instantiate K at its asymptotic threshold.

The second script checks the aggregate bound against exhaustive continuations, exercises both weight updates and routes to explicit target vertices. It tests the return to the origin for 4,096 arbitrary three-record prefixes and checks three examples of the gap for modified bad sets.

The third script compares 52,488 partial face counts with enumeration. It checks 38,820 leaf laws and lengths, small cubic spectra, rounding, the inner walk, 33,867 alternating matrices, translations, 6,144 extensions of the score on irregular coordinate sets and a common list on 15 seeds. It imports the labelled move from `check_prefix.py`.

The locality checker tests 65,535 nonzero Boolean functions of four bits, 65,519 free-set names, the powered graph, 150 short demand profiles, 4,801 index tuples and 640 flagging test-word pairs. It imports the labelled move from `check_prefix.py`. These are finite checks of individual steps. The new circuit results are paper proofs.

For all four PDFs, use XeLaTeX with Noto Serif, Open Sans, DejaVu Sans Mono and Latin Modern Math.

~~~sh
xelatex -interaction=nonstopmode -halt-on-error first-word.tex
xelatex -interaction=nonstopmode -halt-on-error first-word.tex
xelatex -interaction=nonstopmode -halt-on-error prefix.tex
xelatex -interaction=nonstopmode -halt-on-error prefix.tex
xelatex -interaction=nonstopmode -halt-on-error faces.tex
xelatex -interaction=nonstopmode -halt-on-error faces.tex
xelatex -interaction=nonstopmode -halt-on-error any-word.tex
xelatex -interaction=nonstopmode -halt-on-error any-word.tex
~~~

From the repository root, use the Lean toolchain pinned in the project.

~~~sh
cd learning-manufacture/lean
lake build ExposureWalk
lake build
lake env lean Audit.lean
~~~

The module proves the inner-product update, the scalar moment invariant and three exponential inequalities from explicit hypotheses. The namespace `ExposureWalk.Deadline` also proves soundness of the list obstruction, the implication from a regret bound to the certificate inequality, two update bounds and the normalized inequality for partially replaced visits. The namespace `ExposureWalk.Separation` covers the column bound, descent, the final imbalance, the penalized product and the prefix comparison. `Run.additive_tail` proves the additive tail inequality from explicit moment and Markov hypotheses. The module does not verify the Margulis eigenvalue input, instantiate K, compile the circuits or prove the complexity consequences. The connection to walk probabilities and the reductions are paper arguments.
