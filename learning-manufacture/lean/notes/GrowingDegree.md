# Local generators for growing degree

Partial Lean companion to [the manuscript](../../../papers/local-generators-growing-degree/main.tex)
in PR #83. The namespace is `GrowingDegree`. The first group of results is finite.
The asymptotic host theorems A, B and C remain open.

## Shared comparison and transfer

- [FibreComparison](../FibreComparison.lean) defines `Poly` using constants, coordinates,
  XOR, AND and degree weakening. A coordinate can be a bit or an indicator.
  `Poly.substitute` handles repeated use of coordinates. `identity_gap` proves
  the signed identity of §2. `projected_gap` adds the failure probability
  to a supplied correlation bound. `one_row` and `hybrid` implement row replacement.
- [PrivatePeeling](../PrivatePeeling.lean) proves that a private usable pivot
  can be integrated out by exchanging it with a fresh symbol. `after_pin`
  keeps a pivot after any single fixing if every nonempty subset has two.
  `peel` proves equality with the uniform acceptance probability on the
  exceptional rows. `sampler_bound` combines this fact with §2. Given a
  covering list of other rows, their uniform conditional decompositions,
  samplers, degree-one projections on success, and correlation bound ε,
  the advantage is at most the sum of ε plus the failure probability per
  replacement. Each conditional sampler fills the hidden row with the same
  dummy symbol before the restricted test overwrites it.
- [MajorityTransfer](../MajorityTransfer.lean) proves balance for the XOR
  of k+1 disjoint majorities of width 2l+1. Use k = d−1 and l = 32d².
  `circuit_transfer` turns pointwise error ε and gap δ for every approximant
  into gap δ+2ε. `fair_prediction` in FibreComparison gives the fair-pin bound.

## A. Tri-Sum-And

[ReservedMasks](../ReservedMasks.lean) gives explicit equivalences for the
root fibre and both child rules. The two constant-output identities are
kernel checked. `reserved_law` preserves the full joint law when the fresh
mask permutation depends on the reservations. `Masks.restrict` transports
feasibility from the larger request tree to the smaller one when whole
rows with their ordered children are matched. `joint_bound` applies this
only on the tree event in a finite coupling.

[CubicFailure](../CubicFailure.lean) defines the exact real recurrence of §4
and proves its range, geometric decay and cubic amplification. In particular
`double_exponential` gives

$$
p_{h,t}\le \exp(-\exp(h/4000))
\qquad (h\ge10000,\ 10000t\le h).
$$

The estimate is unconditional for that recurrence. Deriving it as the law
of an ideal branching experiment and constructing the Poisson coupling to
the finite host require further proofs.

## B. Products in the alternating group

[ThreeCycleWords](../ThreeCycleWords.lean) uses three-cycles. The commutator
of (0 1 2) and (0 3 4) is (0 1 3). Conjugacy in the alternating group gives
the recursive AND construction. Closure and strict growth of reachable
sets give a diameter bound of 59. `Words.selector` selects arbitrary a,b
in the actual alternating group on five points with at most 59·4ᴸ letters
for a supplied formula of AND depth L. Each letter depends on at most one bit.

[CubeChains](../CubeChains.lean) includes the root equivalence and all
three possible parent positions of §6.2 in `GroupMasks`.

## C. Two chains and product fibres

`Chains.recover` proves the word identity for every length and every group.
`Chains.fibreEquiv` identifies the six fresh letters per step with the
constrained outputs and two residual letters per step. `Chains.disjoint_iff`
allows any extra rows that evaluate to the cube on constant assignments.

[ProductFibre](../ProductFibre.lean) uses n free letters and one closing
letter, with n ≥ 59·4ᴸ. It proves exact mask sampling and the degree-one
indicator property. Under balance, formula and correlation hypotheses,
`Words.fibre_gap` compares any two product values. `Words.fibre_uniform`
compares a fixed fibre with the uniform word by averaging over all targets.

## Remaining work

The original reduction takes the correlation estimate and depth bound for
XOR of majorities as inputs. See below for the discharge of these inputs. Further work includes composing the local
samplers on complete incidence balls, random-host collision and expansion
bounds, explicit hosts and direct access, the regular completion of the
chains and its conditional analysis, the random circuit approximants,
the partition-rank example and the final asymptotic parameter choices.

## Theorem A on the ordered-list model

These modules use `GrowingDegree.TriSum`. A row is an embedding of five
slots into n positions. The law is uniform on the full function space of
2n rows, so equal rows at different indices are allowed.

[TriSumHost](../TriSumHost.lean) and [TriSumCount](../TriSumCount.lean)
bound failure of the peeling condition. If s rows have at most one usable
private occurrence, they use at most v = ⌊(7s+1)/2⌋ variables. Counting both
sets without order gives the bound

$$
\binom{2n}{s}\binom{n}{v}\frac{v^{5s}}{((n)_5)^s}.
$$

[TriSumTail](../TriSumTail.lean) sums this bound. For n ≥ 10 and
r ≤ n / 2⁵⁴, except with probability at most 2⁸² / n, all sets of up to
r outputs are jointly uniform, simultaneously for every single pin and
the empty pin. This holds for arbitrary tests on those rows.
`simultaneous_limit` gives the limit at r = ⌊n / 2⁵⁴⌋.
The constants are deliberately loose. This proves the random Boolean
peeling step of §5, including a linear range of exceptional rows.

[TriSumFibre](../TriSumFibre.lean) proves the conditional decomposition by
an involution exchanging a fresh bit with the root value. It turns
permutations of the seed coins and degree-one visible coordinates into a
bound for tests reading the whole output. Only the first slot of the
root needs to be free for this decomposition.

[TriSumRate](../TriSumRate.lean) and [TriSumReduction](../TriSumReduction.lean)
give the conditional theorem `random_of_routing`. For 0 < η ≤ 1/4096000
and γ = η/2 it proves convergence to zero of the probability of a violation
at degree ⌊n^η⌋ and threshold exp(−n^γ), conditional on

- `Correlation`, the XOR-of-majorities estimate of §2,
- `Routing η`, the existence with high probability of the visible
  projections, covering lists and mask permutations, with a common error
  budget whose expectation is bounded by n³ times the tree recurrence.

The global construction of the routing data and its Poisson comparison
are still needed. The deterministic construction in §7 is separate.

## Discharging correlation in characteristic two

[TriSumCorrelation](../TriSumCorrelation.lean) proves `correlation_proved`
and plugs it into `random_of_routes`. The latter has a single remaining
mathematical input beyond the range of η, namely `Routing η`.

The argument follows the [interpolation proof of Theorem 1](https://arxiv.org/abs/2609.28839)
in characteristic two, specialised to the parameters of #83.

- [MajorityWindow](../MajorityWindow.lean) proves a central binomial bound
  by induction. At most half the subsets in the bottom half of the cube
  have size above m−2d for m ≥ 32d².
- [MajorityShapes](../MajorityShapes.lean) counts retained monomials with
  majority tags. [MajorityWeight](../MajorityWeight.lean) uses a nonnegative
  shifted weight. A change from retained to discarded saves 2d+1 against
  the degree allowance.
- [MajorityBlock](../MajorityBlock.lean) interpolates overflowing
  monomials via the complementary coordinates. [MajorityMultiply](../MajorityMultiply.lean)
  propagates the weight guarantee through an arbitrary Boolean polynomial.
- [MajoritySpan](../MajoritySpan.lean) removes a tag on the agreement set,
  proves termination by weight, constructs point indicators and bounds
  the dimension. [MajorityCorrelation](../MajorityCorrelation.lean) applies
  the result to the polynomial and its complement.

The final bound is 2⁻ᵈ for d disjoint blocks of 64d²+1 bits, for d ≥ 2.

## Depth of the exact Boolean function

[TriSumFormula](../TriSumFormula.lean) gives an AND/negation formula for
the same function used in the correlation estimate. Its binary AND depth
is at most 32⌊log₂ d⌋+140 for d ≥ 1. In particular, the construction
works with repeated occurrences of a coordinate and arbitrary negations.

[MajorityVote](../MajorityVote.lean) uses a probabilistic existence proof.
Start with a random input bit. At each step take a majority of three
independently sampled formulas. [MajorityDepth](../MajorityDepth.lean)
bounds the error recurrence. If the width is at most 2ᴸ, then after
4L+1 steps the error is at most 1/6 on every fixed input. L additional
steps make the sum of errors over the entire input cube less than one.
Some formula therefore agrees everywhere. A balanced XOR combines blocks.
This existence argument concerns the test function used to analyse a
host. It does not construct an explicit host.
