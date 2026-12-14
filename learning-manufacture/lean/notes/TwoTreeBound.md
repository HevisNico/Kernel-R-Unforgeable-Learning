# Two adaptive trees and cubic differences

This is a partial Lean companion to [PR #87](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/87).
The namespace is `ProbeBounds`. The main entry points are
[`two_tree_character`](../TwoTreeBound.lean),
[`Cubic.two_tree_cubic`](../ProbeDerivative.lean) and
[`Quartic.two_tree_character`](../QuarticBound.lean).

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

The second entry point combines the tree estimate with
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

## Remaining work

For the quartic rank theorem, simultaneous mixed rank is a hypothesis.
Its verification for the explicit family, the asymptotic parameter
estimates and the reductions to randomized branching programs and safe
deletion remain open here. The cubic result likewise assumes simultaneous
mixed rank for the proposed tensors.
