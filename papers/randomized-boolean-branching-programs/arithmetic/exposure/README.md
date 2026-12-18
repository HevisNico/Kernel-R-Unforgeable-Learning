# Explicit adaptive exposure-resilient functions for slowly growing entropy

**Kernel R** · Preprint v2 · 16 December 2026

[Paper (PDF, 20 pages)](exposure.pdf) · [Earlier LaTeX source](exposure.tex) · [Lean proofs and assumptions](#lean-proofs) · [Shared layout](../../layout.tex)

[Priority review (PDF, 10 pages)](priority.pdf) · [Review source](priority.tex) · [Search log](priority-searches.csv) · [Literature comparison](prior-work.md)

[Table argument](tables.md) · [Candidate shown first](challenge.md) · [Optimal length](output-length.md) · [Restrictions and branching programs](restrictions.md) · [Original checks](check_exposure.py) · [Output-length checks](check_output.py)

## Optimal length when the candidate is given first

Let $R_\varepsilon(n,k)$ be the largest output length of a deterministic function of $n$ uniform bits for which every observer distinguishing the true output from an independent uniform candidate has advantage at most $\varepsilon$. The observer sees the candidate before reading up to $n-k$ bits adaptively and has unrestricted computation.

**Theorem 13, pp. 10–12.** At fixed $0<\varepsilon<1$ and $k,n-k\to\infty$ the manuscript gives

$$
R_\varepsilon(n,k)=k-\log_2\log_2 k+O_\varepsilon(1).
$$

The upper bound on length holds for every function. It uses equal columns in a list of compatible inputs. Random tables give existence. Projected field inversion attains the claimed length in deterministic polynomial time for growing $k\le\frac1{16}\sqrt{n/\lceil\log_2 n\rceil}$.

**Theorem 15, pp. 12–13.** For any growing $k=o(n)$, take $r=k-\lfloor(\log_2\log_2 k)/2\rfloor$. For a single fixed projection of the inverse at each length, the transcript distance tends to zero and the candidate-first advantage tends to one. The [proof and calculations](output-length.md) include [exact checks](check_output.py) and [recorded output](output-results.txt).

Theorem 1 on page 1 states the transcript guarantee. Lemma 5 on page 4 handles adaptive selection. Pages 5–6 give two explicit constructions. Theorem 2 gives further candidate-first tradeoffs. Theorems 17 and 19 concern the remaining computation. The time bound counts all second-stage layers, including idle transitions.

## Lean proofs

[Draft PR #101](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/101) · [Build and axiom audit at `1c72ff5`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49617848472) · [Reproduce this revision](../../../../RESEARCH.md#verification)

**Theorem 13.** The [proof of the optimal length](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureOptimal.lean#L63) establishes that some function attains the maximum and bounds its length from both sides. This argument needs no character-sum estimate. The efficient construction by projected inversion uses an additional hypothesis.

In the [candidate-first experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureGame.lean#L44), the observer may choose a different test for each candidate. A length $r$ is [attainable](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureOptimal.lean#L15) if some deterministic function with $r$ output bits meets the security requirement. Its running time is unrestricted. For each fixed $0<\varepsilon<1$, the theorem gives separate thresholds for the unread count $k$ and the read count $d=n-k$. The definition of [`loss`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureScale.lean#L13) rounds down both logarithms.

| Claim | Lean declarations in `Exposure` | Character-sum input |
| --- | --- | --- |
| Theorem 13, existence and upper bound on length | [`attainable_of_loss`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureOptimal.lean#L40) · [`upper_length`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureOptimal.lean#L49) · [`optimal_output_length`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureOptimal.lean#L63) | None |
| Theorem 1, polynomial tables and transcript error | [`exact_distribution`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureConstruction.lean#L17) · [`transcript_tolerance`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureTolerance.lean#L15) · [`joint_distance`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureDistance.lean#L56) | None |
| Candidate shown first, polynomial construction for small $k$ | [`candidate_first`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureCandidate.lean#L75) · [`near_full_output`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureRates.lean#L67) | None |
| Theorem 13, projected inversion when $256k^2\lceil\log_2 n\rceil\le n$ | [`inverse_length`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureExplicit.lean#L49) | `SimplePoleBound` |
| Theorem 15, one projection in both observation orders | [`separated`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureSeparation.lean#L18) | `SimplePoleBound` |
| Theorems 17 and 19, residual size and time estimates | [`actual_size`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureActualSize.lean#L17) · [`residual_time`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureResidualTime.lean#L18) | `SimplePoleBound` |

[`Arithmetic.SimplePoleBound`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithPoles.lean#L19) bounds an additive character sum away from the poles. The proofs of the inverse results take this estimate as a hypothesis. The [arithmetic companion](../README.md#lean-proofs) uses the same hypothesis for inversion. Several entries above are finite inequalities with explicit parameter conditions. The paper explains how the parameters yield the asymptotic statements.

## Two questions from 2013

Let $X$ be uniform on $n$ bits. An observer knows the function $f$ and may read up to $n-k$ bits, choosing each address after the previous replies. The observer retains the entire transcript $A(X)$. Can a deterministic polynomial-time function still produce many almost uniform bits given this transcript?

**Claim under review.** For every growing $k\le\lfloor(\log_2 n)/2\rfloor$, let $r=\lfloor k/2\rfloor$. Identify $X$ with a binary field element in any fixed basis, set $0^{-1}=0$, and take any prescribed $r$ independent linear output bits of $X^{-1}$. With $U_r$ uniform and independent, every such observer satisfies

$$
\Delta\big((A(X),f(X)),(A(X),U_r)\big)=O(2^{-k/4}).
$$

For any fixed positive error tolerance the construction can give $k-O(1)$ bits. A second explicit construction by polynomial evaluation has the same guarantees and uses no character-sum bound.

Take $k=\lfloor(\log_2\log_2 n)/2\rfloor$. The result gives affirmative answers, subject to verification, to [Open Questions 2 and 3 of Reshef and Vadhan, pp. 398–399](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/random2013.pdf#page=13).

| Question | Requirement | Where it enters |
| --- | --- | --- |
| 2 | Existence against adaptive reading for some growing $k<\log_2\log_2 n$, linear output and constant error | [The exact tree count](tables.md#2-counting-and-concentration) already proves existence. Both constructions are explicit. |
| 3 | An explicit function against static reading for some growing $k<\log_2 n$, linear output and constant error | A static observer is a special case. [Interpolation](tables.md#4-exact-tables-by-polynomial-evaluation) and [inversion](tables.md#5-arithmetic-realization) give separate realizations. |

**Scope.** The statistical distance averages over the transcript of a uniform input. Arbitrary assignments of the exposed coordinates can select exceptional faces. [Cohen and Shinkar, Theorem 1.3](https://eccc.weizmann.ac.il/report/2014/160/) meet the separate existence requirement of Question 1 in quasipolynomial time. The [priority review](priority.pdf) gives a short static argument using a classical multiplication map and distinguishes the quantitative separation from earlier qualitative results. Historical priority remains unconfirmed.

## Why the transfer works

1. **Count the available choices.** Near a leaf with $k$ unread bits, only $k+1$ addresses are eligible for the last query. Over a full tree on $K$ bits the natural logarithm of the number of schedules per leaf is at most $\ln(k+2)$.
2. **Stop with $K$ unread bits.** For a fixed coordinate set $J$, translate the whole $K$-dimensional table by the uniform input. Polynomial interpolation makes its entries independent and uniform. For inversion, distinct simple poles bound every nontrivial parity of the entries.
3. **Test all suffixes together.** The maximum over suffix trees is unchanged by moving the origin in the face. The event that the prefix selected a bad face is contained in the union of the bad events for the $\binom{n}{K}$ fixed sets. No independence of the selected set from the input is needed.

## Further consequences for inversion

- [The output can be shown first](challenge.md). Even if the observer chooses its reads using a candidate output, the true output and an independent uniform output give distinguishing advantage $2^{-\Omega(k)}$ for $r=\lfloor k/2\rfloor$ in the small range. [Centered moments](restrictions.md#1-more-than-half-a-logarithm-of-hidden-bits) give $k-o(k)$ output bits with vanishing error for every growing $k=o(n)$ and linear output with exponentially small error in $k$ throughout $k\le n$.
- [Residual circuit size](restrictions.md#3-circuits-programs-and-a-size-bound). Suppose the observer leaves $m\to\infty$ bits with $m\le\lfloor\log_2 n\rfloor-1$. Except with probability $o(1)$ over its transcript, a circuit selected specifically for that transcript requires $\Omega(2^m/m)$ fan-in-two gates for any fixed advantage in predicting one prescribed inverse bit.
- [Residual time](restrictions.md#4-a-time-bound-after-arbitrary-adaptive-exposure). After unrestricted adaptive exposure leaving $m$ bits, a width-$2^S$ randomized branching program needs $\Omega(m\log_2(m/S))$ further time steps for fixed advantage when $1\le S=o(m)$. The layer index uses no storage and idle layers count towards time. An additional size bound strengthens this in the small-width range. For example, with $m=\lfloor\sqrt n\rfloor$ and $S=\lfloor\log_2 m\rfloor$ it gives $\Omega(m^2/\log_2^2 m)$ further time steps. The first stage has already seen $n-m$ bits.

For $m=n$ and $S=\log_2 n$ the time estimate remains on the scale of the [arithmetic supplement](../README.md). The [squared-logarithmic bound](../stability/README.md) still requires its stability hypothesis. These calculations do not resolve P versus NP.

## Reproduction

Compiling the earlier LaTeX draft here overwrites the current PDF (`exposure.pdf`).

Compile from this directory in a checkout with TeX Live. The source imports the [shared layout](../../layout.tex). Run the tests with Python 3.10 or later and assertions enabled.

~~~sh
for document in exposure priority
do
  for pass in 1 2 3
  do
    pdflatex -interaction=nonstopmode -halt-on-error "$document.tex" || exit 1
  done
done
python3 -B check_exposure.py > observed.txt
diff -u results.txt observed.txt
python3 -B check_output.py > observed-output.txt
diff -u output-results.txt observed-output.txt
~~~

The [recorded output](results.txt) includes exact optimization over all 65,536 binary tables on four bits, all 65,536 four-valued tables on three bits, and a comparison of the two orders of exposure. In 11,712 of the latter tables the observer benefits strictly from seeing the candidate first. Exact interpolation checks include all 4,096 origins for each of 12 one-dimensional directions. Matrix checks include all 3,160 pairs at length 80 and 2,048 sampled triples at length 600. These lengths use test dimensions chosen to fit the coefficient budget.

The inverse checks use all 7,140 nonzero table masks across the 28 two-coordinate sets at length eight, 34,816 ordered moment terms and 1,008 comparisons with binomial moments at eight bits. A negative control at 16 bits varies coordinates 2, 3 and 4 while observing output bits 0 and 1. The centered second-moment gap for symbol zero is $93/131072$ for inversion and $21/128$ for the identity. Only inversion satisfies the comparison threshold $513/32768$. Program contraction is checked on 8,192 inputs across 32 sampled graphs. The final parameter calculations and logarithmic tree-count comparisons use floating point. Eight of the 385 larger-range parameter choices already have an estimated loss at least $k$ and give a vacuous numerical estimate. The statements are asymptotic.

**Research materials.** Kernel R. [Kernel R — Unforgeable Learning](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning). The [simultaneous translation estimates](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/translations.md) and [arithmetic bounds](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/characters.md) precede these calculations.

## AI disclosure

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
