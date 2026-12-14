# Local generators for growing degree

Lean proofs of the three main theorems of [the manuscript](../../../papers/local-generators-growing-degree/main.tex)
in PR #83. The namespace is `GrowingDegree`. All three proofs use η = 10⁻⁹ and γ = η/2.

| Entry point | Statement |
| --- | --- |
| [theorem_A](../GrowingTheoremA.lean) | Tri-Sum-And on random and explicit hosts |
| [theorem_B](../GrowingTheoremB.lean) | Ordered products in A₅ on random and explicit simple regular hosts |
| [theorem_C](../GrowingTheoremC.lean) | An explicit regular host with exact recovery of the cube and disjoint pinned images for distinct cubes |

The proof of A uses two alternatives to arguments in the paper. A
finite comparison on marked rows replaces Poisson coupling. A family
of modular covers gives direct row access for every sufficiently large
length. The arithmetic cost convention is described at the end.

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

The recurrence is an upper bound on the finite disjoint-witness
probability proved below. The ideal branching experiment and its
Poisson coupling are not needed for this proof.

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

## Scope

The main theorems concern polynomial tests. The generic circuit transfer
estimate above is available. The construction of circuit approximants
and the separate applications to circuits are outside these theorems.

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

The following sections discharge the correlation input and reduce
routing to two estimates on oriented balls.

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

## Routing for A

[TriSumSignal](../TriSumSignal.lean) compiles the formula into tasks and
proves the local identities. [TriSumPlan](../TriSumPlan.lean) describes an
oriented ball with ordered children, a level and an order on seed positions.
For each fixed formula input, `Plan.injective` recovers the coins in this
order, giving a permutation. `Plan.routed` propagates feasible requests.
`Plan.boundary` stops the signal beyond the last level.

[TriSumBall](../TriSumBall.lean) defines `Fits`, which checks the plan
against the host and the pin. `Fits.visible` proves that every nonroot row
has degree at most one on success. [TriSumRouting](../TriSumRouting.lean)
uses one plan per root for all pins. For η = 10⁻⁹ and γ = η/2,
`random_of_balls` proves convergence of the violation probability to zero
given a family of plans satisfying both of the following estimates.

1. With probability tending to one, every pin leaves at most ⌊n / 2⁵⁴⌋
   rows whose plans fail to fit.
2. For every root and all sufficiently large n, the joint probability
   that the plan fits without a pin and the request fails is at most
   n times the cubic recurrence at height ⌊log₂ n / 512⌋ − 1 and
   requested depth 32⌊log₂ d⌋ + 140, where d = ⌊n^η⌋.

The proof below uses a direct estimate on the total error budget, allowing
a constant factor in the polynomial loss. It bypasses the Poisson coupling.

## Deterministic bound for A

[TriSumExplicit](../TriSumExplicit.lean) proves `two_steps` for the
linear classes of §7. Every reservation succeeds with 2t steps for a
request of depth t. A linear-class vertex needs only 2t−1 for t positive.
`Ranked.peelable` removes a highest-ranked exceptional row using two
private linear children. One survives any single pin.

For d ≥ 2, `deterministic_bound` gives the simultaneous advantage bound
2n · 2⁻ᵈ, assuming the class and height conditions on fitting plans and a
ranking for the exceptional rows of each pin. There is no size condition
on the exceptional set. The modular construction below supplies all
these hypotheses.

## A finite alternative to Poisson coupling for A

[DisjointEvents](../DisjointEvents.lean) proves Harris's inequality and
the increasing-event disjoint-occurrence inequality at density at most
one half, by induction over coordinates. [EventBounds](../EventBounds.lean)
bounds the probability of avoiding all events in a bucket. This argument
allows dependence among potential child events.

[MarkedRows](../MarkedRows.lean) uses cells consisting of an ordered row
and a bit. Independently include each cell with odds n / (n)₅, where
(n)₅ counts ordered injective rows. At a fixed vertex each slot and bit
bucket has total odds one. Both bit values contribute in each of three
linear slots. Only the active bit contributes in the two product slots.
[MarkedFailure](../MarkedFailure.lean) defines recursive witnesses with
disjoint row supports at product branches. A linear row needs one
failing child. A product row needs all three. The resulting bound is
exactly the cubic recurrence, with coefficients six and two.

[FixedSample](../FixedSample.lean) expands the product law by subsets
and counts their orderings. [SampleCost](../SampleCost.lean) bounds the
comparison cost for m independent draws restricted to distinct cells by
3m when the total odds are m. [MarkedHost](../MarkedHost.lean) shows
that in the original model the expected probability over row bits of a
witness at any vertex, counted only on hosts with distinct rows, is at
most 6n² times the recurrence. Repeated rows already violate the peeling
condition as soon as its range includes two rows.

[RowDistance](../RowDistance.lean) defines the deleted-row test for a
collision. Passing it gives a unique parent, increasing levels and
uniqueness of the incoming row of each child.

## Closing the random assertion of A

[FreshRow](../FreshRow.lean) resamples one row independently. The ball
after deletion of that row remains unchanged. [BallSize](../BallSize.lean)
bounds the expected number of variables by 5 · 64ʳ at row depth r.
[BallCollisions](../BallCollisions.lean) combines the two-slot estimate
after deletion with a cutoff on the original ball. [PinGeometry](../PinGeometry.lean)
controls all pins at once using the number of ordered pairs of nearby rows.
[GeometryLimit](../GeometryLimit.lean) proves that the probability of
exceeding either exceptional budget tends to zero.

[BallRoles](../BallRoles.lean) and [BuildPlan](../BuildPlan.lean) construct
the plan from the host. [BranchSupport](../BranchSupport.lean) gives disjoint
supports below siblings. [RouteWitness](../RouteWitness.lean) converts a
failed request into a witness. [RowCoins](../RowCoins.lean) exchanges
reserved coins with independent row marks by an involution.
[HostRouting](../HostRouting.lean) bounds the mean total error by
12n³ times the recurrence.

In [RandomTriSum](../RandomTriSum.lean), `random_A` and `random_exponents`
have no routing, correlation, geometry or distributional hypotheses.
For η = 10⁻⁹ and γ = η/2 the probability of a violation tends to zero.
The test and the pin are both quantified inside the host event.

## Explicit hosts at every sufficiently large length

[RankedBall](../RankedBall.lean) proves `Oriented.explicit_bound`. It
suffices to separate slot zero from every product position and to pass
the deleted-row test on balls of radius 2R+3, with R the routing height.
A root near a pin serves as the centre for ranking all its exceptions.

[CoverIndex](../CoverIndex.lean) implements the family in `GrowingDegree.Cover`.
For n ≥ 5 choose s = ⌊log₂(⌊n/5⌋) / 4⌋ and B = 2ˢ. Each of five
variable classes has B⁴ indexed positions. Unused positions are allowed.
An index within a class encodes a two-by-two matrix congruent to the
identity modulo two, with entries modulo 2B. The four base-B digits
store its columns after removing the parity bits. Each row number
decomposes into a type below 160 and an index below B⁴.

[ConeMoves](../ConeMoves.lean) uses one integral involution per type and
slot. For type t and slot a, let u = 4(5t+a). On an integer column (x,y),
write z = x−uy and replace (x,y) by (z+u(2z−y), 2z−y). Apply this to both
columns of a row and reduce modulo 2B to obtain its variable in class a.
[ModularFrame](../ModularFrame.lean) proves that the encoding preserves the
action and that any starting frame can be normalised to send some point
to (1,0) modulo 2B.

[CoverWalk](../CoverWalk.lean) lifts graph walks to bounded integral
points, cancelling immediate reversals. The cone of the last label
satisfies |x−uy| ≤ |y| and |y| > 0. Distinct labels give disjoint cones.
[CoverGirth](../CoverGirth.lean) uses the bound 2²⁵ per step. If two
different positions of one deleted row were reachable, the two lifts
ending at the row would be congruent and small enough to be equal, yet
lie in disjoint cones. [ExplicitTriSum](../ExplicitTriSum.lean) combines
this with the deterministic estimate to prove both advantage bounds.

## Access cost

[AccessModel](../AccessModel.lean) defines integer expressions, their
evaluation and a bit-cost model. The row and slot indices, constants
0 through 5, and the radix B are available as atoms. Computing B uses
division by five, a bit-length computation, division by four and a shift.
Every atom is charged (⌊log₂ n⌋+2)². Addition, subtraction, multiplication,
Euclidean division and remainder are charged the square of the sum of
the operand widths. This is an arithmetic cost model, without a machine
simulation or a claim about the runtime of the Lean evaluator.

[AccessProgram](../AccessProgram.lean) proves that a single fixed expression
returns the slot of `Cover.host` on all valid inputs, with cost at most
d(⌊log₂ n⌋+2)² for a constant d. Summing over the 10n positions gives
the polynomial listing bound in `theorem_A`.

## Theorem B on explicit hosts

[TripleDistance](../TripleDistance.lean) orients rows using distances with
one row deleted. [TriplePacket](../TriplePacket.lean) and
[TripleFibre](../TripleFibre.lean) put the prescribed product at the root
and split inverse words in cyclic order. [TriplePlan](../TriplePlan.lean)
and [TriplePermutation](../TriplePermutation.lean) give a bijection for
each fixed word input. [TripleProjection](../TripleProjection.lean)
proves that the other indicators have degree at most one.
[TripleHybrid](../TripleHybrid.lean) proves the finite bound m·2⁻ᵈ
assuming two private positions in some row of each nonempty subset of
the exceptions. [TripleGirth](../TripleGirth.lean) supplies this condition
for every single pin under a uniform local tree assumption.

[TripleWalk](../TripleWalk.lean) certifies that assumption by lifting
walks into disjoint cones. [TripleSheets](../TripleSheets.lean) builds
the regular matching from twelve permutations.
[TripleDigits](../TripleDigits.lean) and [TripleCover](../TripleCover.lean)
implement them on matrices congruent to the identity modulo 2 or 3.
[TripleLengths](../TripleLengths.lean) combines copies of the two systems
using an explicit modular inverse. [ExplicitTriple](../ExplicitTriple.lean)
proves `Triple.explicit_B` for all sufficiently large q with n = 3q and
m = 4q. The construction is executable.

## Theorem B on uniform simple matchings

[TripleConfig](../TripleConfig.lean) represents each simple labelled
matching with its unique ordered host. The projection to matchings is
injective, and every simple matching gives such a configuration by
taking the first coordinate in each slot. This retains all labels on
the four copies of each variable. The explicit family proves eventual
nonemptiness.

[TripleSwap](../TripleSwap.lean) exchanges two matched slots in distant
rows while preserving simplicity. [TripleCounting](../TripleCounting.lean)
counts the inverse operations. For fixed slots I and variables S the
probability of sending I into S is at most (4|S|/n)^|I| when
432 + |I| + n ≤ 3m. Thus no asymptotic enumeration of regular
hypergraphs is needed.

[TriplePeel](../TriplePeel.lean) allows the two private variables to
occur on different rows. [TripleRisk](../TripleRisk.lean) and
[TripleTail](../TripleTail.lean) bound the probability of a dense
subset of size 2 through n/K² by 2K³/n, with K = 131072.
[TripleCollision](../TripleCollision.lean) uses a second switching.
One endpoint of a deleted row can be exchanged while preserving
both paths to the root. Both slots can then be recovered from a
neighborhood of size at most W = 36·12^(R+1), giving probability
at most W²/n at a fixed root.

[TripleExceptions](../TripleExceptions.lean) controls every pin using
a common budget of W³ + 12W rows. [TripleWindow](../TripleWindow.lean)
shows this fits the expansion estimate. [RandomTriple](../RandomTriple.lean)
proves that the probability of any violating pin and polynomial test
tends to zero, with eventual upper bound 2K³/n + 2/W.

## Direct access for B

[TripleAccess](../TripleAccess.lean) uses the integer operations from A.
The additional derived inputs are the two radices and the power used
in the modular inverse. With L = ⌊log₂ q⌋, the exponents are at most L
and the intermediate powers have width bounded by (2L+8)². Reads
of these inputs are charged (2L+8)⁶ to cover repeated multiplication.
[TripleProgram](../TripleProgram.lean) encodes the four digits and
the two reflections. [TripleIndex](../TripleIndex.lean) verifies one
comparison selecting the component. The program charges both branches.
[GrowingTheoremB](../GrowingTheoremB.lean) proves a bound of d(2L+8)⁶
per slot and the coarser polynomial bound 12dq(2q+8)⁶ for listing all
slots. As for A, this is a bound within the stated arithmetic model.

## Theorem C on disjoint pinned images

[GrowingTheoremC](../GrowingTheoremC.lean) defines `cubeHost l h` for the
explicit arithmetic condition `Cube.Ready l`. [CubeParameters](../CubeParameters.lean)
proves that this condition holds for every sufficiently large l. The
host has 30l+3 variables and 40l+4 ordered triples. The designated
variable is `Cube.designated l`. The two cases of `Cube.fixing` are the
empty pin and the fixing of this variable to any element of A₅.

### Completing the chains

[CubeLayout](../CubeLayout.lean) specifies the ordered triples of the
two chains and the centre. [CubeRead](../CubeRead.lean) proves that
these triples evaluate to the recursive chain outputs. The two
incidences of each chain variable use colours 0 and 1. The designated
variable also uses colour 2. [CubePorts](../CubePorts.lean) indexes the
12l+1 missing incidences. [CubeWire](../CubeWire.lean) fills each one
using a different matching edge. The old factor goes on the right so
conditioning acts by a right translation on that row.

[CubeHost](../CubeHost.lean) rules out equal unordered triples. It also
proves that every variable-colour pair is covered. Equality of the two
cardinalities turns this surjection into the required bijection between
ordered slots and four labelled copies of each variable.

### Auxiliary rows

[CubeCover](../CubeCover.lean) uses the coprime components of B to
construct two ternary layers and one matching layer.
[CubeMatching](../CubeMatching.lean) pads each binary edge with a private
leaf for the distance calculation. The observed product ignores that
leaf. The equivalence `Aux.split` separates the unused coins.

[CubeBranch](../CubeBranch.lean) passes the inverse word to the single
active child of a binary edge. [CubePlan](../CubePlan.lean) proves that
two consecutive steps cannot both incur that cost. Doubling the
routing radius therefore suffices. [CubeConditional](../CubeConditional.lean)
and [CubePermutation](../CubePermutation.lean) give the exact conditional
law and the coin permutation. [CubeProjection](../CubeProjection.lean)
proves the degree-one property and the hybrid bound. [CubeLaw](../CubeLaw.lean)
restores the fixed right factors by permuting the indicator coordinates.

### Combining the estimates

[CubeWord](../CubeWord.lean) retains three outputs in each block as
side information. Conditional on them, Aᵢ is a right translate of the
free letter AᵢBᵢ⁻¹, and the centre is a right translate of the closing
letter. [CubeCore](../CubeCore.lean) applies the product-fibre comparison
to this shorter word of length l+1. The result costs 2⁻ᵈ.

[CubeGlue](../CubeGlue.lean) first replaces the auxiliary rows by
independent uniform outputs conditional on the old variables, then
replaces the chain outputs. [CubeSeed](../CubeSeed.lean) identifies
the indexed generator with these two blocks. [CubeEstimate](../CubeEstimate.lean)
bounds the total gap by (3(12l+1)+1)·2⁻ᵈ, including the empty pin by
averaging. [CubeImage](../CubeImage.lean) certifies that the decoder
uses only output projections, multiplication and inversion. Applying it
gives z³. Conversely, constant seeds witness an intersection whenever
the cubes agree.
