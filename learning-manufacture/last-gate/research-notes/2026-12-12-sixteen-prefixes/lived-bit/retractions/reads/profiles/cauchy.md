# Randomized adaptive reads of an explicit Cauchy form

**Author** — Nicolas Breuillaud

Let $p\ge2n$ be an odd prime. Over $\mathbb F_p$ take the matrix
$M_{ij}=(i+j+1)^{-1}$ for $0\le i,j<n$, and fix any public subset
$E$ of $(p-1)/2$ field elements. On a uniform word $X$ predict

$$
\mathbf1[X^\top M X\in E].
$$

One query returns a whole field element. Use the same randomized
layered model and $B=1+T^{-1}\sum_t I(X;Z_t\mid R)$ as in the
[profile bound](README.md). Arbitrary adaptive addresses are allowed.
**There is no read-count condition here.** Put

$$
v=\min\left\{\log_2 n,\ \tfrac12\log_2 p,\
\log_2(n\log_2 p/B)\right\}.
$$

If $v\to\infty$, average success $1/2+\epsilon$ for constant
$\epsilon>0$ requires

$$
T/n\ \ge\ v-8\log_2(v+2)-O_\epsilon(1).
$$

For example, with $p\ge n^2$ and $B=O(\log n)$ the lower bound is
$(1-o(1))n\log_2 n$. This concerns the field access model. Encoding
each symbol by a string of trits changes the query model.

## 1. Trimming and paying for a coordinate set

Use the [sampled colouring](colouring.md) with $0<\eta<\epsilon/10$.
Suppose $k=\lceil 1+T/n\rceil\le v-8\log_2(v+2)$. For sufficiently
large $v$ all size requirements hold. In particular with constants
depending on $\eta$,

$$
m=\Theta_\eta(n/(2^k k^2)),\qquad m=\Omega_\eta(v^6),\qquad
k^4B=O_\eta(m\log_2 p/v^2).
$$

For the last inequality use $B\le n\log_2 p/2^v$ and
$k^6 2^{k-v}=O(v^{-2})$.

Trim each private set to the first $m$ available indices, keeping
smaller sets intact. Except on mass at most $\eta/2$, both sizes
are $m$. Let $K=\sum_{j=0}^m\binom nj\le(en/m)^m$ for large $v$.
For any conditional distribution on at most $K$ choices, the chance
of observing one of conditional probability below $\eta/K$ is at
most $\eta$. Apply this separately to the two private sets given
the opposite stem, header and public data.

The [exact entropy identity](colouring.md) also bounds each expected
extension loss $J$ by $O_\eta(k^4B)$. By Markov's inequality and a
union bound, apart from at most $5\eta$ mass, both sizes are $m$ and

$$
\Delta_A+\Delta_{B'}\le
2m\log_2(en/m)+2\log_2(1/\eta)+O_\eta(k^4B).
$$

The resulting bound on the **sum of the cell losses** and the size
conditions are cell properties. Keep all cells satisfying them. The
individual conditional probabilities or extension losses may vary
within a cell. No pointwise restriction is made inside any retained cell.

## 2. Mixing on retained cells

Every disjoint square cross-block of $M+M^\top=2M$ is invertible.
Indeed a linear combination of its columns vanishing on $m$ rows
gives a rational function with $m$ distinct possible simple poles
and $m$ distinct zeros disjoint from them. Clearing denominators
yields a polynomial of degree at most $m-1$ with $m$ roots. It is
zero, and evaluating the cleared expression at each pole forces
every coefficient to vanish.

For every nonconstant additive character of the quadratic value, the
[Gram matrix calculation](../partition.md) bounds its mean on a cell
by $p^{-m/2}2^{(\Delta_A+\Delta_{B'})/2}$. The same calculation works
over every prime field. The sum of absolute normalized Fourier
coefficients of the indicator of $E$ is at most $\sqrt p$ by
Parseval and Cauchy–Schwarz. The deviation of the positive fraction
in a cell from $|E|/p$ is therefore at most

$$
2^{-\left((m-1)\log_2 p-\Delta_A-\Delta_{B'}\right)/2}.
$$

To see the slack explicitly, use
$\log_2(en/m)\le k+2\log_2 k+O_\eta(1)\le v-6\log_2(v+2)+O_\eta(1)$.
Since $\log_2 p\ge2v$,

$$
1-\frac{2\log_2(en/m)}{\log_2 p}
\ \ge\ \frac{6\log_2(v+2)-O_\eta(1)}{v}.
$$

After normalization by $m\log_2 p$, the loss from the header is
$O_\eta(1/v^2)$ and the loss of one rank is $1/m$. Thus the displayed
deviation vanishes uniformly. The output is constant on each retained
cell, giving total success at most $1/2+5\eta+o(1)$, a contradiction.

## 3. Randomized prediction of the zero predicate

The same bound on $T/n$ applies to the **zero test**
$\mathbf1[X^\top M X=0]$ under a distribution giving equal probability
to the two outcomes. This makes the comparison with the deterministic
Cauchy result direct. Under uniform inputs, always answering nonzero
would already succeed with high probability.

Specifically, choose the outcome by a fair coin and sample uniformly
from its class. Measure $B$ under this input law. A worst-case success
guarantee implies the required average one. The following change of
measure is needed since the inputs within a cell are no longer uniform.

Let $P_0$ be the uniform-input probability of the zero class. On the
whole input space take two disjoint sets of $\lfloor n/2\rfloor$
coordinates, fixing any remaining coordinate. The same full-rank
character estimate gives
$|P_0-1/p|\le p^{-\lfloor n/2\rfloor/2}=o(1/p)$.
Thus the balanced input law has density at most $2p$ relative to
the uniform input law, for all sufficiently large $n$.

Use the same window cuts, now selected under the balanced law.
The per-input size estimates and $H(G\mid W)=O_\eta(k^4B)$ still
hold. For each value of $W$, retain headers with conditional probability
at least $2^{-H(G\mid W)/\eta}$, where the exponent uses the global
conditional entropy in bits. Markov's inequality for conditional
surprisal discards at most $\eta$ probability. If the entropy is zero
the realized header is unique. There are at most
$2^{H(G\mid W)/\eta}$ retained headers per $W$.

Measure cell sizes and both leg losses in the full ambient space.
For fixed $W,G$ and a fixed red stem, at most $K$ choices of $A$
are possible. Each cell with $\Delta_{B'}>d$ covers at most a
$2^{-d}$ fraction of that stem cylinder. Distinct stem cylinders
are disjoint at this header, even when some extensions violate the
header. The uniform volume with excessive loss is therefore at most
$K2^{-d}$ per header. The joint likelihood ratio of the actual
experiment to independent uniform inputs and fair colours with the
same tapes and lists is at most $2p\,2^{2k}$. Consequently taking

$$
d=\log_2 K+H(G\mid W)/\eta+2k+\log_2(2p/\eta)
$$

loses at most another $\eta$ per side on retained headers.
The extra $O_\eta(\log p+k)$ in the sum of losses is negligible
compared with the slack in Section 2. In fact the deviation bound
there is $o(1/p)$ because the exponent divided by $\log_2 p$
tends to infinity.

On each retained cell the uniform zero fraction is therefore
$1/p+o(1/p)$, uniformly in the cell. The sampling likelihood of the
colour is constant across the cell. Reweighting the two classes
by $1/(2P_0)$ and $1/(2(1-P_0))$ respectively gives a conditional
zero fraction $1/2+o(1)$. Counting small sets, dropped headers and
large losses costs less than $5\eta$. The same contradiction follows.

## 4. Comparison with earlier bounds

* [Beame, Saks, Sun and Vee, JACM 2003](https://homes.cs.washington.edu/~beame/papers/randomts.pdf),
  Theorem 6.9 and the amplification discussion, already give a
  randomized logarithmic order for large-alphabet decision problems.
  Their theorem uses a Hankel family, a program size bound and a
  worst-case error guarantee. The present argument uses a fixed Cauchy
  matrix, uniform inputs, constant advantage and average retained
  information.
* [CSLib Frontier, PaddedEpochColoring](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/BranchingProgram/PaddedEpochColoring.html)
  establishes the base-two improvement in balanced private-set size
  and a leading coefficient of one for deterministic exact computation
  of the fixed Cauchy zero predicate at $p\ge4n^4$. Its quartic block count
  and its base-two scale are important points of comparison. The
  sampled colouring here keeps the original input marginal and charges
  the information in the colouring. Section 3 treats the same
  zero predicate with randomized error under a balanced input law. At $p\ge n^2$ the half-logarithm
  term in $v$ already permits a leading $\log_2 n$ for logarithmic memory.
* [Beame and Kornerup, Section 7](https://eccc.weizmann.ac.il/report/2023/005/download/)
  motivate the choice of inexpensive state boundaries. Our cost is
  conditional entropy given the random tape. The
  [previous comparison](../comparison.md) explains the distinction.

This comparison is specific to these statements. It makes no claim
of priority or of an unrestricted logarithmic bound for binary or
ternary inputs.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
