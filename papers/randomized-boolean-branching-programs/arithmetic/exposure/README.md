# Explicit adaptive exposure-resilient functions for slowly growing entropy

**Nicolas Breuillaud** · Preprint and calculations · 15 December 2026

[Paper (PDF, 16 pages)](exposure.pdf) · [LaTeX source](exposure.tex) · [Shared layout](../../layout.tex)

[Table argument](tables.md) · [Output shown first](challenge.md) · [Restrictions and branching programs](restrictions.md) · [Finite checks](check_exposure.py) · [Recorded output](results.txt) · [Literature comparison](prior-work.md)

Theorem 1 on page 1 states the transcript guarantee. Lemma 5 on page 4 handles the adaptive choice of the remaining coordinates. Pages 5–6 give separate explicit constructions. Theorem 2 concerns the experiment in which the observer sees a candidate output first. Theorems 14 and 16 concern the complexity of the remaining function. The time bound counts all second-stage layers, including idle transitions.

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

**Scope.** The statistical distance averages over the transcript of a uniform input. Arbitrary assignments of the exposed coordinates can select exceptional faces. The argument leaves the worst-case bit-fixing question, Open Question 1, unresolved. The [literature comparison](prior-work.md) establishes no priority claim.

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

Compile from this directory in a checkout with TeX Live. The source imports the [shared layout](../../layout.tex). Run the tests with Python 3.10 or later and assertions enabled.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error exposure.tex
pdflatex -interaction=nonstopmode -halt-on-error exposure.tex
python3 -B check_exposure.py > observed.txt
diff -u results.txt observed.txt
~~~

The [recorded output](results.txt) includes exact optimization over all 65,536 binary tables on four bits, all 65,536 four-valued tables on three bits, and a comparison of the two orders of exposure. In 11,712 of the latter tables the observer benefits strictly from seeing the candidate first. Exact interpolation checks include all 4,096 origins for each of 12 one-dimensional directions. Matrix checks include all 3,160 pairs at length 80 and 2,048 sampled triples at length 600. These lengths use test dimensions chosen to fit the coefficient budget.

The inverse checks use all 7,140 nonzero table masks across the 28 two-coordinate sets at length eight, 34,816 ordered moment terms and 1,008 comparisons with binomial moments at eight bits. A negative control at 16 bits varies coordinates 2, 3 and 4 while observing output bits 0 and 1. The centered second-moment gap for symbol zero is $93/131072$ for inversion and $21/128$ for the identity. Only inversion satisfies the comparison threshold $513/32768$. Program contraction is checked on 8,192 inputs across 32 sampled graphs. The final parameter calculations and logarithmic tree-count comparisons use floating point. Eight of the 385 larger-range parameter choices already have an estimated loss at least $k$ and give a vacuous numerical estimate. The statements are asymptotic.

**Research materials.** Breuillaud, Nicolas. [Kernel R — Unforgeable Learning](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning). The [simultaneous translation estimates](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/translations.md) and [arithmetic bounds](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/characters.md) precede these calculations.

## AI disclosure and verification

[Kernel R project statement](../../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to the paper and calculations.** Nicolas Breuillaud identified the timing ambiguity, supplied the clock counterexample and identified the need for the 16-bit control. ChatGPT (OpenAI) developed the mathematical arguments, wrote the paper and documentation, searched the literature and implemented and ran the finite checks. The arguments have not been independently verified or formalized in Lean. The computations test finite identities and parameter choices. They do not certify the asymptotic claims.
