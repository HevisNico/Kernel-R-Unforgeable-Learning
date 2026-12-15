# Time–space lower bounds for randomized branching programs

This guide follows [the article in PR #87](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/a264b4abd7968761f1dc5733597d0edbfdc3b6fb/papers/randomized-boolean-branching-programs).
Names in the table are relative to `ProbeBounds`. The asymptotic statements
use explicit finite thresholds or quantify over every positive slack.

| Result | Lean entry point |
| --- | --- |
| One final bit | [Time.Full.leading_time_space](../SharpTime.lean) |
| Expected probe count | [Time.Full.expected_time_space](../TimeInput.lean) |
| Average state entropy | [Time.Full.information_time_space](../EntropyTime.lean) |
| Small correlation | [Time.Full.small_correlation](../SmallInput.lean) |
| Four translations | [Quartic.two_tree_character](../QuarticBound.lean) |
| Mixed rank and subcube bias | [Quartic.two_tree_of_rank](../QuarticRank.lean) |
| Rank at every integer size | [Quartic.AllSizes.simultaneous](../RankInterval.lean) |
| Degree-three obstruction | [Obstruction.degree_three](../CubicObstruction.lean) |
| Linear circuits over both fields | [Time.Deletion.linear_circuit](../M2Existence.lean) |
| Safe deletion | [Time.Deletion.safe_deletion](../M2Theorem.lean) |

## Finite correlation estimate

[`two_tree_character`](../TwoTreeBound.lean) proves
[equation (2) of overlap.md](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/0419fb30de2b5231c42592cddb88fd48d06487f5/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/cubic/overlap.md).
It works with an arbitrary finite nonempty input alphabet and a character of
a finite abelian group. The application takes both to be the same prime field.

- [ProbeTree](../ProbeTree.lean) allows a different continuation at every
  answer and repeated probes. Changing any subset of the unread coordinates
  preserves both the value and the unread set. The read bound counts
  distinct positions. The second tree needs its unread bound only on
  paths with nonzero value.
- [ProbeShort](../ProbeShort.lean) counts the panels of b positions missed
  by the first tree. The reciprocal of the path-dependent probability
  gives an unbiased estimator with second moment at most 1/π.
- [ProbeMoments](../ProbeMoments.lean) and [ProbeMarks](../ProbeMarks.lean)
  prove that the two copies in the squared modulus use the same list of
  d independent marks, giving the d-th power of the intersection density.
- [ProbeCancellation](../ProbeCancellation.lean) exchanges the common
  unread coordinates with those of an independent word. The exchange is
  an involution because both paths stay fixed. This implements averaging
  on the conditional subcube without enumerating pairs of leaves.
- [ProbeSecond](../ProbeSecond.lean) bounds the diagonal and off-diagonal
  terms. [ProbeLeaves](../ProbeLeaves.lean) chooses a fixed-size subset
  of each sufficiently large unread set outside the panel. Sampling a
  full word and overwriting the panel is equivalent to sampling only
  outside coordinates.

## From mixed rank to character bias

The auxiliary theorem `Cubic.two_tree_cubic` combines the tree estimate with
[section 1 of forms.md](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/0419fb30de2b5231c42592cddb88fd48d06487f5/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/cubic/forms.md).

[ProbeShift](../ProbeShift.lean) proves character cancellation by translation.
[ProbeRank](../ProbeRank.lean) bounds the squared mean by the proportion
of shifts in the kernel of the mixed difference. Rank-nullity computes
that proportion exactly.

[ProbeCubic](../ProbeCubic.lean) expands the three increments of an
ordered cubic into all six assignments. The two coordinate restrictions
are linear projections, so the resulting bilinear map has zero rows and
columns outside the selected sets. [ProbeDerivative](../ProbeDerivative.lean)
chooses disjoint 8b-sets inside any 16b or more free positions. Under
`Cubic.Strong C b`, their mixed map has rank at least 4b, which yields
bias at most p⁻²ᵇ for every nontrivial character.

## Degree-three obstruction

The article asks whether a polynomial of degree at most three can have
small bias on **every** large coordinate subcube after four translations.
This question uses no mixed-rank assumption.

- [CubicFlat](../CubicFlat.lean) represents the polynomial by ordered
  cubic, quadratic, linear and constant coefficients. Repeated indices
  are allowed. Its third difference is the cubic polarization. For a
  fixed distinct first pair of panels, the coefficient of each coordinate
  vanishes when the two remaining panels have the same field value under
  that coordinate’s linear test.
- [CubicCollision](../CubicCollision.lean) proves a collision probability
  of at least 1/p and bounds the two remaining exceptional events by 2/M,
  where M is the number of panels.
- [CubicObstruction](../CubicObstruction.lean) proves that with probability
  at least 1/(2p) − 2/M the tuple is nonexceptional and the difference
  is constant on a subcube with at least n/(2p) free positions.
  `bias_barrier` forces β ≥ 1 when M > 4p and 2pa ≤ n.

## Four translations

[ProbeExceptional](../ProbeExceptional.lean) proves the exceptional contribution
in [the four-translation estimate](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/c5e94e31c8b92b47d40e5b28527f3bd6e7fc7e7e/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/box.md).
For four independent uniform b-sets, either pair coinciding or the two
symmetric differences agreeing has probability at most 3 / choose(n,b).
The proof encodes each exceptional tuple by one of three tags and three
panels. This step does not use a bias assumption.

[ProbeTranslate](../ProbeTranslate.lean) proves (3). Both translations
can touch the same coordinate. The coefficient is invariant under their
sum because the path stays fixed whenever the coefficient is nonzero,
and the reverse translation gives the converse.

[ProbeBox](../ProbeBox.lean) proves the weighted four-corner inequality
(5) for any rectangular complex matrix. [ProbeFourth](../ProbeFourth.lean)
combines it with (3) and Jensen to remove the first tree in (6).

[ProbeCorners](../ProbeCorners.lean) pairs paths twice. The four corners
share one list of marks, so the surviving factor is the d-th power of the
density of their common free set. Resampling that set preserves all four
paths. [QuarticBound](../QuarticBound.lean) handles small intersections
directly and applies the assumed subcube bound on larger intersections.
The theorem `Quartic.two_tree_character` gives (2) with the signed
difference (1) and the exact exceptional term 3 / choose(n,b).

## From quartic rank to the box estimate

[ProbePolar](../ProbePolar.lean) applies the finite difference product
rule to a coordinate times an ordered cubic. Four differences yield
four groups of six assignments. No division by a factorial is involved.

[QuarticRank](../QuarticRank.lean) proves `Quartic.two_tree_of_rank`,
following [forms.md](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/c5e94e31c8b92b47d40e5b28527f3bd6e7fc7e7e/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/forms.md).
Set h = 4k and assume 2b ≤ h. For each nonexceptional tuple the two
directions have nonempty, unequal supports of size at most 2b each.
Among 2h + 4b free positions, two disjoint h-sets can be selected outside
both supports. Assuming rank at least 2k on every such pair of blocks,
rank-nullity gives bias at most p⁻ᵏ, where p is the field cardinality.

## Simultaneous rank for the binary construction

The [quartic section of the paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a264b4abd7968761f1dc5733597d0edbfdc3b6fb/papers/randomized-boolean-branching-programs/quartics.tex)
uses two independent uniform words. The following results address the
ordered binary tensor with h = 4k. All names below are in ProbeBounds.

* [QuarticOnto](../QuarticOnto.lean) isolates a pivot outside both
  coordinate blocks. Scaling a single ordered coefficient independently
  sets one cross entry. The restricted map has rank at most that of the
  ambient mixed difference.
* [KernelSampling](../KernelSampling.lean) samples all linear maps from
  a t-dimensional space and rejects non-injections. When the kernel has
  dimension greater than t, at least half the maps into it are injective.
  A non-injection together with a vector can be encoded by a nonzero
  kernel witness and a perturbed map.
* [KernelFourier](../KernelFourier.lean) expands the zero test in additive
  characters. [KernelTail](../KernelTail.lean) compares the two averages.
  At bias at most p⁻ʰᵗ and t ≤ h/2, a fixed restriction fails with
  probability at most 4 / p^(ht/2).
* [QuarticStrong](../QuarticStrong.lean) and [QuarticCount](../QuarticCount.lean)
  take a union bound over at most choose(n,h)^4 p^(2h) restrictions.
  Padding sparse supports to h positions provides an explicit encoding.
* [PowerBias](../PowerBias.lean) and [QuarticPower](../QuarticPower.lean)
  bound the bias by n^4 / p^q. The exponents are distinct and every
  nonzero linear test produces a nonzero univariate polynomial.
* [QuarticBudget](../QuarticBudget.lean) and [QuarticWindow](../QuarticWindow.lean)
  choose t = 8l + 24 for the least l with n ≤ h p^l. This choice gives
  an explicit sufficient range, with no attempt to optimize constants.
* [QuarticModulus](../QuarticModulus.lean) proves irreducibility of
  X^(2·3^j) + X^(3^j) + 1 over the binary field. [QuarticBinary](../QuarticBinary.lean)
  uses the power basis in increasing degree. For c ≥ 4 and N ≥ 2c the
  seed length q is the largest 2·3^j ≤ N/c, and n = N − 2q.
* [QuarticEvaluator](../QuarticEvaluator.lean) proves that the four
  polynomial evaluations compute the tensor form. For N < 2c the
  evaluator returns zero.

With D = 3c and L = floor(log₂ n) + 1, the sizes are h = 4k with
256L ≤ h and 2D(8·64D + 24)h ≤ n. The lemma `Binary.first_size`
gives an explicit sufficient length for the first size to belong to
this range. `Binary.common_seed` gives one pair working at all sizes.
`Binary.failure_length` bounds the probability of any rank failure by
2/N. `Binary.simultaneous_trees` gives the same bound on the probability
that any eligible pair of trees violates the correlation estimate,
even when the trees are chosen after seeing both words.

## Randomized Boolean branching programs

[TimeInput](../TimeInput.lean) contains the two full-input theorems
`ProbeBounds.Time.Full.time_space` and
`ProbeBounds.Time.Full.expected_time_space`. For fixed c ≥ 4 and ε > 0
there are a > 0 and R such that for every 1 ≤ S with RS ≤ N, success
at least 1/2 + ε implies T ≥ a N log₂(N/S). In the second theorem T is
the mean number of probes. Both use the explicit binary function above.

The input is uniform on all N-bit words. Its addresses split in order
into the data, A and B. The program can query any address at any step,
including previously queried addresses. Its time-dependent transitions
use at most 2^S states per layer. The random tape has an arbitrary finite
law independent of the word. For variable time the output must remain
fixed from the declared stopping time onward.

### Proof of the order bound

This is a width-cap variant of the
[program reduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a264b4abd7968761f1dc5733597d0edbfdc3b6fb/papers/randomized-boolean-branching-programs/programs.tex).
It trades the leading constant for a shorter sampling argument.

1. [TimeColors](../TimeColors.lean) and [TimeSampling](../TimeSampling.lean)
   sample two independent uniform positions on a fixed path. For each
   position visited in d blocks, use weight 2^d when d ≤ D and all
   those blocks have the designated colour, and zero otherwise. The
   product has mean one for disjoint eligible block sets and zero
   otherwise. Write z = B/n for block length B and data length n.
   With r blocks, discarding paths with fewer than m positions missed
   by either colour leaves mass between 1 − (2rz/D + rz² + 2m·2^D/n)
   and one. The estimates hold for each path separately.
2. [TimeBlocks](../TimeBlocks.lean) builds a decision tree for each
   block. Each record specifies its exit state and two incidence bits.
   [TimeVerify](../TimeVerify.lean) proves that both colour verifiers
   accept precisely the true record passing the two size tests.
   [TimeRecords](../TimeRecords.lean) and [TimeAverage](../TimeAverage.lean)
   sum over at most (4·2^S)^r records with weights at most 2^(2D).
3. [TimeBox](../TimeBox.lean), [TimeScale](../TimeScale.lean) and
   [TimeCost](../TimeCost.lean) take r = 2^(4D), b = floor(n/2^(48D)),
   m = 2^(46D)b and rank index k = 32Db. The two-tree correlation is
   at most 2^(-b). For 2^(96D)S ≤ N and 4TC ≤ DN, the correlation on
   good seeds is at most 6/C provided D exceeds the fixed thresholds.
4. [TimeRandom](../TimeRandom.lean) averages over both seed words and
   the private tape. [TimeBound](../TimeBound.lean) chooses
   D = floor(log₂(N/S)/96). Any positive integer C with 4/C < ε
   gives a = 1/(768C) for sufficiently large N/S.
   [TimeExpected](../TimeExpected.lean) truncates at the floor of twice
   the mean divided by ε. [TimeInput](../TimeInput.lean) shows that
   providing both seed words for free simulates each original program
   step for step and preserves the uniform law.

### Leading coefficient for bounded time

[SharpTime](../SharpTime.lean) proves
`ProbeBounds.Time.Full.leading_time_space`. For fixed c ≥ 4, ε > 0
and η > 0, a single threshold R works for every machine and tape law
above. If RS ≤ N and success is at least 1/2 + ε, then

  T ≥ ((1 − 2/c)/8 − η) N log₂(N/S).

The proof chooses the slack independently of the advantage. The mean
time theorem above still gives the order bound.

1. Choose integers C > 4/ε and K > 51/η. Each side samples H independent
   uniform addresses. [SharpAnchor](../SharpAnchor.lean) selects one
   visited in at most (K+2)t blocks whenever possible. Choose H so
   ((K+1)/(K+2))^H ≤ 1/C. [SharpSampling](../SharpSampling.lean)
   bounds the loss from selection failures, collisions and small
   unread sets. The selected address need not be uniform.
2. [SharpRecords](../SharpRecords.lean) and [SharpAverage](../SharpAverage.lean)
   record the visit bits of all candidates. Thus the selection is
   determined by the record and costs 2H extra bits per block.
3. Set t = floor(log₂(N/S)/(8K+50)), L = (K+4)t and r = 2^(4t).
   [SharpScale](../SharpScale.lean) uses b = floor(n/2^((8K+40)t)),
   m = 2^((7K+37)t)b and k = 16Lb. [SharpBox](../SharpBox.lean)
   bounds the fourth-moment overhead by 2^((8L+4)b), leaving enough
   room for correlation at most 2^(-b).
4. [SharpCost](../SharpCost.lean) and [SharpLimit](../SharpLimit.lean)
   show that T ≤ Ktn forces success at most 1/2 + 4/C once t is
   sufficiently large. Use n ≥ (1 − 2/c)N and log₂(N/S) ≤ (8K+51)t
   to conclude.

### Average conditional state entropy

[EntropyTime](../EntropyTime.lean) proves
`ProbeBounds.Time.Full.information_time_space` with the same leading
coefficient for a real budget S ≥ 1 and horizon T ≥ 1. This version
allows any finite state space. Its hypothesis is

  1 + (1/T) ∑_{i=1}^T H(Zᵢ | R₀) ≤ S,

where R₀ is the independent private tape. [EntropyBits](../EntropyBits.lean)
defines Shannon entropy as the mean negative binary logarithm of the
state probability on the full uniform word. [EntropyCuts](../EntropyCuts.lean)
defines `Full.information` by averaging over tapes.

1. For each tape choose one offset h < B. Across all offsets the block
   exits jB+h+1 cover each original layer exactly once. Averaging gives
   an offset whose sum of exit entropies is at most the tape's total
   divided by B. [EntropyShift](../EntropyShift.lean) adds B−h−1 idle
   steps at the start and stores just the answer after T.
2. Keep states with probability at least 2^(-W), where W = 2^(8t)⌊S⌋.
   There are at most 2^W such states per exit. A discarded execution
   incurs at least W bits of surprise across its exits.
   [EntropyRecords](../EntropyRecords.lean) and
   [EntropyAverage](../EntropyAverage.lean) restrict the sum of records
   while keeping the data distribution uniform.
3. [EntropyCost](../EntropyCost.lean) transfers the charge from the full
   word to the seed and data split. [EntropyLimit](../EntropyLimit.lean)
   averages over tapes before using the information budget. The cost
   is at most 1/C since 2r⌊S⌋C ≤ W and T ≤ rB.
4. Use the preceding rank and record bounds at K+1 and width parameter
   W. Taking t = floor(log₂(N/⌊S⌋)/(8K+66)) leaves one block for
   padding. The resulting coefficient K/(8K+67) tends to 1/8.

### Small correlation under a width cap

[SmallAdvantage](../SmallAdvantage.lean) gives two results for fixed
0 < α < 1/9, arbitrary η > 0 and T ≤ α n log₂(n/S), once n/S is
large enough. In both results the width is at most 2^S.

- `Time.Small.tensor_correlation` bounds absolute correlation by
  2^(−n^(1−9α−η)) for any finite field, nontrivial character and
  fixed tensor with the stated mixed rank at the selected size.
- `Time.Small.small_correlation` gives the same bound for the binary
  construction, averaging the absolute correlation over both uniform
  coefficient words and the private tape.

[SmallInput](../SmallInput.lean) proves `Time.Full.small_correlation`.
For each 0 < β < (1−2/c)/9, some γ > 0 satisfies
|2 Pr[correct] − 1| ≤ 2^(−N^γ) when T ≤ β N log₂(N/S) and N/S is
sufficiently large. The program can probe all N bits.

#### Finite estimates

Write k = ⌈α log₂(n/S)⌉, d = 2^(9k+104) k^72 and a = ⌊n/d⌋.
[SmallRate](../SmallRate.lean) gives correlation at most 2^(−a)
for the binary construction if k ≥ max(16, denominator(3c)),
d k^8 S ≤ n and T ≤ kn. [SmallGrowth](../SmallGrowth.lean)
absorbs the polynomial factors as n/S grows.

1. [SmallWitness](../SmallWitness.lean) uses 8(k+2) candidates per side
   to prove existence of a colouring leaving at least 4m unread positions
   on each side. [SmallChernoff](../SmallChernoff.lean) proves exponential
   tails for a fresh sample of H coordinates with replacement.
2. [SmallSelection](../SmallSelection.lean) chooses a colouring from
   the sample visit vectors. Both counts must reach 2Hm/n if such a
   colouring exists. The union over colours and sides costs at most
   2^(r+1) exp(−Hm/(3n)), with r = k^8.
3. [SmallRecords](../SmallRecords.lean) supplies the same sample to
   both verifier inputs. [SmallCorrelation](../SmallCorrelation.lean)
   counts both copies of the visit bits, so at most (2^S 2^(2H))^r
   records contribute. [SmallScale](../SmallScale.lean) and
   [SmallError](../SmallError.lean) bound each of the sampling and
   record errors by 2^(−a−2).
4. [SmallTime](../SmallTime.lean) applies the two-tree estimate.
   [SmallRank](../SmallRank.lean) uses the rank window with parameter
   2b for panel size b, making the exceptional probability at most
   2^(−a−1). [SmallBoolean](../SmallBoolean.lean) averages over
   the coefficients and tape.

## Ternary templates and safe deletion

[M2Reduction](../M2Reduction.lean) proves
`Time.Deletion.safe_deletion_reduction`. Given a linear-size ternary
computation for a tensor satisfying the rank window, the compiler
produces a public template of length n ≤ L ≤ Kn. For each fixed ε > 0
the bound T > b L log₂(L/S) holds for success at least 1/2 + ε
once L/S exceeds a constant. The constants are uniform in the finite
state space, the independent tape law and the solver.

- [M2Circuit](../M2Circuit.lean), [M2Table](../M2Table.lean) and
  [M2Rails](../M2Rails.lean) encode each two-input operation by a
  nine-way choice and implications to the three wire values. Prefix
  sums enforce one choice. The slack bits are uniquely determined.
  [M2Compile](../M2Compile.lean) runs independent copies in parallel.
- [M2Cycle](../M2Cycle.lean), [M2Switch](../M2Switch.lean) and
  [M2Physical](../M2Physical.lean) prove that the correct output vector
  indexes the only open edge. All switches and paired signals are forced.
- [M2System](../M2System.lean) ties the occurrences of each signal
  directly in a cycle. Each occurrence uses one equation port and
  two link ports. A link writer occupies both ports unless displaced.
  This removes the need for separate copy lessons.
  [M2Ports](../M2Ports.lean), [M2Cover](../M2Cover.lean) and
  [M2Template](../M2Template.lean) prove distinct supports, arity and
  incidence at most three, a full reference cover, a blocked conflict,
  unique repair after singleton loss and the label bound for safe outputs.
- [M2Probe](../M2Probe.lean) simulates a whole support probe by one
  trit read. [M2Phase](../M2Phase.lean), [M2Fourier](../M2Fourier.lean)
  and [M2Deletion](../M2Deletion.lean) bound success by
  1/2 + 1/(2p) + pδ for p = 3^e labels and single-word correlation δ.
  [M2Lower](../M2Lower.lean) supplies the correlation estimate.
  [M2Size](../M2Size.lean) transfers the logarithmic bound to lesson count.

### Rank at every integer size

[RankArbitrary](../RankArbitrary.lean) tests failure by the strict
inequality 2 rank < h. This handles odd dimensions without rounding
the required rank down. [RankInteger](../RankInteger.lean) takes the
union bound over legal directions and panels of size h.

[RankInterval](../RankInterval.lean) assumes character bias at most
p^(−q), n ≤ Dq and n ≤ p^L. For every integer h with 128L ≤ h and
2D(512D + 24)h ≤ n, `single_size` bounds failure by p^(−r), where

  r = max(h, min(⌊h²/16⌋, ⌊q/4⌋)).

The proof reserves part of the bias budget for extra kernel tests.
The probability of any failure over the interval is at most p^(−L).
[M2Tensor](../M2Tensor.lean) specializes to D = 3, q = n and
L = ⌊log₂ n⌋ + 1. For n ≥ 2, `AllRanks.half` covers every integer
256⌊log₂ n⌋ ≤ h ≤ n/9360. The earlier multiples-of-four window used by
the time bound follows from `AllRanks.ranks`.

### Linear circuits over the binary and ternary fields

[M2Existence](../M2Existence.lean) proves `Time.Deletion.linear_binary`
and `Time.Deletion.linear_ternary` by specializing one construction.
For p in {2, 3} and every n = 4^t, one fixed good tensor has a circuit
over the field of size p with at most h n wires and gates combined.
The constant h is independent of t.

- [M2Random](../M2Random.lean), [M2Sparse](../M2Sparse.lean) and
  [M2Compress](../M2Compress.lean) scatter eight entries per column.
  More than four distinct neighbours per column on average suffice
  for a singleton row on each light nonempty support.
- [M2Spread](../M2Spread.lean) bounds the probability that a sampled
  row vanishes by 13/24 in the binary case and 3/8 in the ternary case. [M2Amplify](../M2Amplify.lean) bounds the
  probability of too few nonzero rows using the expectation of
  16 raised to the negative output weight. A union bound fixes one
  matrix for all dense words.
- [M2Build](../M2Build.lean) and [M2Sum](../M2Sum.lean) count the
  gates and wires added by each operation. [M2Encode](../M2Encode.lean)
  builds a systematic encoder of length 2n with relative weight at
  least 1/8192 on every nonzero input.
- [M2Product](../M2Product.lean) tests a nonzero functional on four
  independent encoder rows. [M2Bias](../M2Bias.lean) gives bias at most
  p^(-n) for a linear number of scaled products. This suffices for
  [M2Tensor](../M2Tensor.lean) to fix a single list meeting all rank
  tests. [M2Evaluate](../M2Evaluate.lean) evaluates the encoder once
  and adds three multiplications and one weighted addition per term.

[M2Theorem](../M2Theorem.lean) proves `Time.Deletion.safe_deletion`
by instantiating the reduction. Each template has a unique exact cover
after the loss, and the same conflicting pair works for every input.
At least one member of that pair is safe. The lower bound applies to
solvers returning any safe blocked lesson.
