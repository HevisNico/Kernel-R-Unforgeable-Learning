# Boolean quadratic tests in Lean

This is a partial formalisation of the paper in PR #72, at revision
`8be5d4a6b2becd440bdcd88c2e5a9cf1aa1eb049`. All names below are in
`BooleanQuadratic`, with finite-alphabet results in `Alphabet`, binary subspace
results in `Fibre` and the growing-rank results in `TriSum`.

## What is proved

| Paper | Lean entry points | Scope |
| --- | --- | --- |
| B | `tsa_necessary`, `labelled_necessary` | Necessity of $m=o(n^{3/2})$ for arbitrary length sequences, already for linear tests. |
| B | `sublinear_exact`, `sublinear_fools` | If $m=o(n)$, the entire output word is exactly uniform with high probability. |
| B | `tsa_pairs_iff`, `bounded_iff` | Sharp $n^{3/2}$ threshold for two-output XORs and for simultaneous exact uniformity of all sets of at most $r$ outputs, for any fixed $r\ge 2$. |
| B | `TriSum.linear_iff` | Sharp threshold for all linear tests with arbitrary support. |
| B | `TriSum.local_iff` | All polar ranks, simultaneously on any choice of up to $R$ outputs, provided $R\ge 2$ and $(8R)^{120}\le n$ eventually. |
| B | `TriSum.power_iff`, `TriSum.polylog_iff` | Arbitrary support and polar rank at most $R(n)$ where $R(n)^{960}\le n$ eventually, or any fixed power of the logarithm as specified below. |
| B | `TriSum.high_suffices` | Conditional reduction of the full sufficient direction to the high-rank phase estimate. |
| D | `classification_forward`, `affine_gap` | Non-affinity and 2-resilience are necessary whenever $m>n$ eventually. Every affine host with $m>n$ admits a linear test of gap $1/2$. |
| A | `necessary`, `exists_shift`, `family_necessary`, `all_exponents`, `bounded_family` | The Walsh obstruction for any correlated set of $k$ slots. The shifted elementary symmetric family realizes the exact $n^{k/2}$ threshold for fixed support. Any shift with nonzero coefficient works, including the first one in mask order. |
| E | `mean_iff`, `public_optimizer`, `tsa_mean_lower`, `local_expansion` | Mean convergence, simultaneous choice of signed tests, and the leading constant for Tri-Sum-And at $m=2n$. See the bounds below. |
| E | `TriSum.linear_expansion`, `TriSum.rank_expansion` | Leading term with a uniform second-order error for unrestricted linear tests and growing-rank quadratics with arbitrary support. |
| C | `growing_supports`, `short_C` | The short-support step of §5, including simultaneous exact uniformity on up to $L^{21}$ outputs at the stated logarithmic loss. |
| F | `Alphabet.necessaryA`, `Alphabet.necessaryB`, `Alphabet.necessary` | Both necessary conditions for event tests over any finite field when $m>n\lvert X\rvert$ eventually. The pinning obstruction already applies for $m\ge n$. |
| Five-row example | `Five.pairwise_uniform`, `Five.tu`, `Five.parity`, `Five.linear_upper`, `Five.quadratic`, `Five.upper` | Pairwise independence, $D_1=1/16$, $D_2=5/64$ and optimality against every Boolean test. |

## Model and quantifiers

In [BooleanQuadratic.lean](../BooleanQuadratic.lean), a row is an injection
from the disjoint sum of two finite slot types into the seed coordinates.
A host is a function from output indices to rows. Uniform counting on this
function space samples the rows independently and permits repetitions.
The split into two summands singles out slots for the proof. The lemma
`reorder` transports the model across any slot permutation. Positions are
zero-based. Results about probabilities are used once the seed is at
least as long as a row.

`Test b` generates polynomials of degree at most $b$ using constants,
projections, XOR, multiplication and degree weakening. `Small b F ε` bounds
every admissible test on the fixed generator $F$. Thus the public host is
sampled before the maximum is taken. [MeanGap.lean](../MeanGap.lean)
constructs that maximum, proves `gap_accept` for the conversion between
phase and acceptance probabilities and orients a maximizer on each host.
`Below k M` is the limit $M(n)/\sqrt{n^k}\to0$.

## Proof routes

* For necessity, condition on the selected ordered label of each row.
  Two equal labels make the mean pair correlation at least the squared
  Walsh coefficient by independent averaging over the two completions.
  The completions may overlap. The falling-factorial birthday bound then
  yields the obstruction without any regularity assumption on $M$.
* [BoundedTests.lean](../BoundedTests.lean) counts small unions of seed
  positions. A set of $s$ rows with more than $(k+2d)s/2$ distinct
  positions has a row sharing fewer than $k$ slots. For a predicate on
  $k+d$ slots satisfying `Level`, integrating that row makes its output
  uniform conditional on the other outputs. Peeling proves exact joint
  uniformity. [SmallSupports.lean](../SmallSupports.lean) allows the
  support bound to grow. [Sublinear.lean](../Sublinear.lean) saves two
  factorials by counting unordered sets of rows and positions.
* [PhaseTransfer.lean](../PhaseTransfer.lean) proves Walsh inversion,
  Parseval, flatness and the Fourier cost of a quadratic. `kernelMass`
  is the fraction of directions with constant first difference.
  `fourier_cost` states that its square root times the spectral one-norm
  is one. `phase_transfer` isolates the estimates still needed on the
  random host.
* [FiveRows.lean](../FiveRows.lean) checks the density on the 32 output
  words using kernel reduction. The three characters in the density
  give the linear upper bound and total variation. The proof never
  enumerates all quadratic tests.

## Tri-Sum-And at growing rank

Write $d$ for the polar rank. The Lean condition
`(directions q).card ≤ 2^r` measures $d\le r$. The set of directions is
the annihilator of the polar kernel. [QuadraticSpectrum.lean](../QuadraticSpectrum.lean)
proves that the nonzero Walsh coefficients form a translate of this set,
and that its cardinality times `kernelMass q` is one. The support of all
spectral words of weight at most $w$ has size at most $(d+1)w$.

[RankThreshold.lean](../RankThreshold.lean) proves that each of the
following classes has threshold $m=o(n^{3/2})$, with the host public
before maximization.

* All linear tests.
* All quadratic tests with $d\le \lfloor\log_2 n\rfloor^b$ for any fixed
  integer $b\ge 2$, including $b=61$.
* All quadratic tests with $d\le R(n)$ for any sequence satisfying
  $(R(n)^8)^{120}\le n$ eventually. The exponents here and in the local
  bound are sufficient estimates, with no optimality claim.

The proofs use three steps.

1. For a short parity, [PrivateProducts.lean](../PrivateProducts.lean)
   integrates out two private product inputs for a factor $1/2$.
   [ShortParity.lean](../ShortParity.lean) counts small vertex unions.
   On the expansion event with $K=12$, a nonzero bias at weight $t$
   is at most $2^{-(t-\lfloor t/12\rfloor)}$ and the label has weight at
   most $\lfloor t/12\rfloor$.
2. [LabelSupport.lean](../LabelSupport.lean) groups the rows of a
   subspace by equal coordinate functionals. Small classes require
   vertices of multiplicity at least three. In the label kernel, this
   yields $|\operatorname{supp} U|\ge s\dim U$ for every subspace under
   the stated expansion and small-set conditions.
   [FibreMass.lean](../FibreMass.lean) proves the weighted-sum lemma
   using a single greedy basis. Give coordinate $i$ the total weight
   of words having a one there, with word weight $\rho^{|v|}$.
   The basis costs at most $1/s$ of the total. The supporting line
   inequality for $a\mapsto\rho^a$ then bounds the sum by the one
   obtained on the basis with parameter $\rho^s$. Applying this first
   to each fibre and then to the label image gives a bound with the
   sum of their dimensions in the exponent.
   [GrowingQuadratics.lean](../GrowingQuadratics.lean) uses $s=2$,
   $\rho=3/5$ to bound the squared image phase mean by
   $((1+\rho^2)^2/2)^d$ on the local good event.
3. [PolarCover.lean](../PolarCover.lean) shows that a symmetric binary
   matrix of rank $d$ and maximum codegree $k$ has a vertex cover of
   size at most $d+(d+1)dk$. [ProductCodegree.lean](../ProductCodegree.lean)
   bounds the codegree by counting two stars with common leaves.
   [PinnedCount.lean](../PinnedCount.lean) marks one representative of
   each product avoiding the cover. Each needs a further occurrence.
   [ClosedCount.lean](../ClosedCount.lean) then counts assignments of the
   parity slots. Together these counts give [PinRisk.lean](../PinRisk.lean)'s
   long-parity estimate. It applies to closed subhosts with covered odd
   products. [SpectralReduction.lean](../SpectralReduction.lean) replaces
   outputs outside the union of short spectral words by independent
   fair bits. Only long parity coefficients contribute to the change.

## Mean bounds

For $n\ge5$ and any $b\ge1$, [MeanLower.lean](../MeanLower.lean) proves

$$
\mathbb E D_b \ge \frac{3}{2n}-\frac{75}{4n^2}.
$$

This bound allows arbitrary support. The unordered label space retains
the factor $3!$. For $n\ge10$, [LocalMean.lean](../LocalMean.lean)
also proves, with $D_{b,r}$ the maximum over tests depending on at most
$r\ge2$ outputs,

$$
\left|\mathbb E D_{b,r}-\frac{3}{2n}\right|
\le \frac{19+\mathrm{budget}(r)}{n^2}.
$$

The constant depends on $r$. A pair sharing exactly its three parity
positions contributes at most $1/8$. The remaining error counts pairs
with extra overlap and larger dense subhosts.

[RankMean.lean](../RankMean.lean) gives another estimate at $m=2n$.
Let $D_{\le R}^{\rm rank}$ maximize over quadratics of polar rank at most
$R$, allowing dependence on all outputs. If $R(n)^{960}\le n$ eventually,
then for all sufficiently large $n$,

$$
\left|\mathbb E D_{\le R}^{\rm rank}-\frac{3}{2n}\right|
\le \frac{19+\mathrm{budget}(11)}{n^2}.
$$

The same bound holds for $D_1$. The proof uses the fixed exceptional-pair
estimate through size 11. Larger dense sets contribute a summable error
up to the growing cutoff, and the long-parity failure probability is at
most $3/n^2$ in the stated regime.

## Remaining arguments

B still needs the high-rank phase estimate for unrestricted quadratic
tests. Precisely, `TriSum.high_suffices` takes `HighTail M R` as a
hypothesis, for example at `R = logRank 61`. This asks that, for every
fixed positive threshold, the probability of a test of larger rank with
absolute image phase mean above the threshold tends to zero. The
repeated-product and affine-kernel analysis needed for this step is
open. A and C need the top-degree rank and bias estimates. D and F need
the sufficient direction and quantitative high-probability bounds.
E still needs the upper estimate at unrestricted quadratic rank and the
general Walsh-mass asymptotic.

## Verification

Run the following commands in the Lean package directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```
