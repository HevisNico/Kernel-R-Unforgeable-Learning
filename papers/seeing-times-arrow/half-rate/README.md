# Time's arrow at half the frame rate

Research draft for independent review, Kernel R, 19 December 2026. [Article, 16 pages](paper.pdf) · [Supplement, 5 pages](extensions.pdf) · [Priority assessment](../priority.md) · [Search log](../search-log.md) · [Bibliography](references.bib)

The manuscript accompanies the original [letter](../paper.pdf) and [graph estimates](../graphs.pdf). Pages 13–14 compare precedents and identify research roles. The bibliography is shared with the supplement. No priority claim is attached to the numerical threshold or the qualitative parity pattern.

## Where to start

- Pages 1–2 state the two optimal densities and the order of limits. A lab receives all even or all odd frames of a single stationary path. The two testing problems have different alternatives. Communication is a worst-case total budget over the entire movie.
- Page 3 gives an operator criterion for testing two path laws with matching marginals. The lower bound uses mixing and arbitrarily long windows. No uniform mixing time is assumed.
- Pages 4–6 give an affine map of order four and a bound uniform in movie length. A different four-word permutation leaks direction in four frames. The sampling profile on page 6 belongs to the affine example.
- Pages 7–8 give a block construction that turns fresh noise into an exactly uniform label. The two-step kernel resets exactly. The observed one-step mutual information is a stationary quantity.
- Pages 9–10 adapt the graph bounds and packing proof. The update radius is finite at a prescribed accuracy. It may grow as the accuracy increases.
- Pages 11–12 bound how much memory can remain hidden at maximal hidden time asymmetry. The same transition must pass both tests. The joint construction has zero asymmetry at every lag at least two. The affine example, which retains a direction at odd lags, is separate.
- Pages 13–16 place the results in context and give linked references. The model measures divergence of paths with all site labels fixed. A heat interpretation would require additional physical assumptions.

## Build and reproduce

Use a full TeX Live installation with pdfLaTeX, and Python 3.10 or later with NumPy. The checks were run with NumPy 2.3.5. All graphics are drawn inline in TikZ. No external data or live network access is required.

```sh
sh build.sh
OPENBLAS_NUM_THREADS=1 python3 -W error check.py
OPENBLAS_NUM_THREADS=1 python3 -W error check_extensions.py
```

The build produces both PDFs from the two main LaTeX files, the common layout and the typeset references. The BibTeX file is provided for reuse. The recorded runs are in [checks.txt](checks.txt) and [extensions-checks.txt](extensions-checks.txt). Final floating-point digits may depend on the linear algebra library.

## What the diagnostics check

1. Rational comparisons certify the finite existence bounds on page 5. The script calculates the entropy threshold by bisection and evaluates the limiting profile in the first figure.
2. Enumerating all binary sign paths through 15 transitions gives normalized singular values for the interlaced observations at three noise levels.
3. On 16 states, full path tables check the shift on odd frames. Powers of the transition check the finite-size divergence identity. A second example tests one word of the transformed process with a larger minimum weight.
4. Symbolic sets check which innovations the raw four-word permutation shares. Exact binomial sums up to floating-point rounding give the corresponding one-bit advantage for the repetition mask. That mask illustrates the diagnostic and has strength one.
5. On 16 states with a nonuniform stationary law, rational arithmetic checks uniform label extraction, stationarity and the exact two-step reset. Floating-point singular values test the bound against independent frames.
6. On 64 states with two repetition blocks, interval splitting and four noise levels, 16,384 rational comparisons check the reverse likelihood bound pointwise. Floating-point calculations also check the entropy decomposition and independence of the previous frame from the new cosets. These tiny codes do not approximate the limiting rates.
7. The limiting entries of the table on page 11 come directly from the formulas.

## New supplement

Pages E1–E3 compare profiles at fixed lag. The update draws a latent bit from its posterior given a noisy repetition block, applies an affine transition and redisplays noisy repetitions. At every fixed odd lag from three on the limiting arrow is proportional to the error exponent of majority decoding. This improves the original profile for all sufficiently large fixed odd lags. Every fixed positive chain eventually mixes. Pages E4–E5 use fixed-weight preliminary flips and give an improved simultaneous lower bound at low noise.

The separate checks evaluate the half-step counterexample derived from the earlier three-state generator, verify the latent-channel identity in a 256-state example and test correlations between interlaced pairs through seven external transitions. Stable log-likelihood calculations give the per-block coefficient at lengths up to 401. Exhaustive small-block calculations verify 6,648 inequalities with rational input probabilities and floating-point logarithms. These are diagnostics for the supplement.

## Independent review priorities

- Check the factorization over transcripts with prior entanglement, and the conditioning on all mask increments in Proposition 3. Strong correlations unchanged by reversal can remain visible.
- Check that the construction of Lemma 4 gives a deterministic label off a small fixed set of cosets. A coupling with a rare error on every coset would need a separate reverse likelihood argument.
- Check the direction of the conditional entropy bound on page 11 and the choice of a small positive auxiliary noise after fixing the block length on page 12.
- Check the constants in the graph packing for arbitrary fixed block sizes. The examples on expanders give a positive linear communication budget for each fixed accuracy. The proof does not identify its best coefficient.
- For noise below the threshold, the entire boundary between the two optimal endpoints remains open. The first odd-lag profile is suboptimal at sufficiently large fixed odd lags by E1. The sharp envelope is unknown. The finite diagnostics are neither a formal proof nor a priority check.

## Related Kernel R manuscripts

The new results build on the [letter and supplement in PR 138](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/138) and the [graph manuscripts from PR 126](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/126). The article links to specific versions. Its sharp movie claims and the joint threshold require independent mathematical review. No historical priority claim is intended.
