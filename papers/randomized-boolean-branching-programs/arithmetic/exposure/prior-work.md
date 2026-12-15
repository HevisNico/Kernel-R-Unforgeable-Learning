# Scope of the literature comparison

**Nicolas Breuillaud** · 15 December 2026 · [Results and checks](README.md) · [Preliminary search log](searches.csv)

[Full review (PDF)](priority.pdf) · [LaTeX source](priority.tex) · [Extended search log](priority-searches.csv) · [Output-length calculation](output-length.md)

## Assessment of the candidate-first result

At fixed error the manuscript gives an optimal length of $k-\log_2\log_2 k+O_\varepsilon(1)$ for growing $k$ and $n-k$. A random function suffices for existence. The explicit projected inverse meets this length for growing $k\le\frac1{16}\sqrt{n/\lceil\log_2 n\rceil}$. The converse applies to any function, including functions with very uneven preimage sizes. The search did not locate an earlier matching converse and construction in this precise experiment.

[Dodis, Sahai and Smith, Section 4.1 and Lemma 5](https://web.cs.ucla.edu/~sahai/work/web/2001%20Publications/Eurocrypt2001.pdf) already separate the two orders of observation. [Reshef's thesis, Lemmas 4.2 and 4.4](https://www.math.harvard.edu/media/reshef.pdf) gives a detailed quantitative treatment. The comparison in Theorem 15 of the manuscript concerns a single projection of inversion at a common output length approaching $k$, with the two advantages tending to zero and one.

## Questions and definitions

[Yakir Reshef and Salil Vadhan, *On Extractors and Exposure-Resilient Functions for Sublogarithmic Entropy*](https://doi.org/10.1002/rsa.20424), Random Structures & Algorithms 42 (2013), 386–401, is the source of the questions. This comparison uses the [published numbering](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/random2013.pdf). The [preprint](https://arxiv.org/abs/1003.4029) uses the same question numbers.

| Published reference | Relevant distinction |
| --- | --- |
| Definitions 2.6 and 2.8, Lemma 2.9 | The source is uniform and the joint test includes the transcript. The addresses may be chosen adaptively in Definition 2.8. |
| Theorems 4.6 and 4.7 | The random-function arguments count possible observers. In Theorem 4.7 the entropy condition includes $\log\log n$. The [count here](tables.md#2-counting-and-concentration) uses the number of eligible coordinates at each depth. |
| Section 5, Question 2 | Existence in the adaptive experiment for a growing $k<\log\log n$, with linear output and fixed error. The count alone gives this conclusion. |
| Section 5, Question 3 | Explicit construction for the static experiment for a growing $k<\log n$, with linear output and fixed error. The [two realizations](tables.md#4-exact-tables-by-polynomial-evaluation) meet the adaptive requirement as well. |
| Section 5, Question 1 | [Cohen and Shinkar, Theorem 1.3](https://eccc.weizmann.ac.il/report/2014/160/) handle arbitrary fixed assignments at $k>\log\log n+2\log\log\log n+O_\varepsilon(1)$ in quasipolynomial time. This meets the existence condition of Question 1. |

The [static comparison on page 3](priority.pdf#page=3) derives Question 3 directly from a classical vectorial bent function with uniform nonzero differences. It gives a quantitative example showing why the same proof fails with adaptive reads. [Pudlák and Rödl, Theorem 4.1](https://arxiv.org/abs/1904.07949) reach triply logarithmic entropy with zero-fixing sources. Those sources require every exposed bit to be zero.

## Other models and ingredients

- [Yevgeniy Dodis, Amit Sahai and Adam Smith, *On Perfect and Adaptive Security in Exposure-Resilient Cryptography*](https://web.cs.ucla.edu/~sahai/work/web/2001%20Publications/Eurocrypt2001.pdf), EUROCRYPT 2001. Definition 5 allows the observer to use the candidate output to choose its reads. Theorem 5 gives an existence result from limited independence with an additive logarithmic loss in the input length, for the stronger almost-perfect resilience property. [The separate calculation](challenge.md) bounds distinguishing advantage in the Definition 5 experiment and specifies the dependence on the number of hidden bits.
- [Jesse Kamp and David Zuckerman, *Deterministic Extractors for Bit-Fixing Sources and Exposure-Resilient Cryptography*](https://www.cs.utexas.edu/~diz/pubs/erf.pdf), SIAM Journal on Computing 36 (2006). Section 5 derives adaptive security via almost-perfect resilience. Theorem 5.5 takes $k=n^{1/2+\gamma}$, $0<\gamma\le 1/2$.
- [Dean Doron and Ori Fridman, *Bit-Fixing Extractors for Almost-Logarithmic Entropy*](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.33), RANDOM 2025. Their extractor treats arbitrary fixed assignments at almost-logarithmic entropy. This distinction in the source model is essential when comparing parameters.
- [Bruno P. Cavalar and Zhenjian Lu, *Algorithms and Lower Bounds for Comparator Circuits from Shrinkage*](https://doi.org/10.1007/s00453-022-01091-y), Algorithmica 85 (2023), Section 4. Their average-case bounds include the $n^2/\log^2 n$ scale for deterministic branching programs. The [size calculation](restrictions.md#3-circuits-programs-and-a-size-bound) applies a related restriction and counting argument to a fixed inverse bit after adaptive reads.
- [Todd Cochrane and Christopher Pinner, *Using Stepanov’s Method for Exponential Sums Involving Rational Functions*](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=2), equations (1.7) and (1.9), provide the rational sum estimate. [Victor Shoup, *New Algorithms for Finding Irreducible Polynomials over Finite Fields*](https://www.shoup.net/papers/detirred.pdf) provides deterministic field construction in fixed characteristic. The interpolation construction uses its own quadratic tower.
- Nicolas Breuillaud, [*Kernel R — Unforgeable Learning*](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning), [arithmetic estimates](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/characters.md), [translation bound](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/translations.md) and [program reduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/programs.md). The last two are used in the residual time calculation. The exposure result itself is independent of the branching-program time bound.

## Search coverage and limits

The [extended review](priority.pdf) records 288 web expressions, 48 full-text literature expressions and eight academic searches in [a separate log](priority-searches.csv). The eight searches returned 480 records with 432 distinct identifiers. Only selected works received a theorem-level comparison. A complete forward-citation graph was unavailable. The comparisons are provisional.

The [preliminary log](searches.csv) records 75 web search expressions in 28 groups and three scholarly searches. Search terms included the original title and DOI, static and adaptive exposure, the order in which the challenge is shown, entropy below a logarithm, bit-fixing sources, field inversion, restrictions and branching-program size. Citation-index coverage was incomplete. Terminology differs across extraction, coding and cryptography, and some unpublished results may be absent from the indices.

No earlier explicit polynomial-time construction for the adaptive transcript experiment throughout the arbitrarily slowly growing regime was located. The multiplication argument for the static question is a deduction from an existing construction. Neither the priority of that deduction nor the current status of an open problem follows from a search.

## AI disclosure

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
