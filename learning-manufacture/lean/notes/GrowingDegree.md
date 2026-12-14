# Local generators for growing degree

Partial Lean companion to [the manuscript](../../../papers/local-generators-growing-degree/main.tex)
in PR #83. The namespace is `GrowingDegree`. All results below are finite.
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

The external correlation estimate and logarithmic-depth construction for
XOR of majorities are inputs. Further work includes composing the local
samplers on complete incidence balls, random-host collision and expansion
bounds, explicit hosts and direct access, the regular completion of the
chains and its conditional analysis, the random circuit approximants,
the partition-rank example and the final asymptotic parameter choices.
