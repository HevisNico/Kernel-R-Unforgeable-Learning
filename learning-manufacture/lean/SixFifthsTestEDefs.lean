module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

/-! The numerical hypothesis of test E (6) of Proposition `pr:tests` of the
six-fifths paper, copied verbatim from the cut part (`SixFifths.Cut.countIn`
and `SixFifths.Cut.TestE` in `SixFifthsCutCount` and `SixFifthsCutTests`).
`U` holds the unread ordinary positions of `x` and `V` the unread positions
of `y` reflected by `i ↦ n-1-i`. Both definitions unfold to the same terms as
the originals, so `Iff.rfl` identifies them. -/
@[expose] public section
noncomputable section
namespace SixFifths.ETest
open Finset

/-- `|S ∩ [lo,hi)|` (verbatim copy of `SixFifths.Cut.countIn`). -/
def countIn (S : Finset ℕ) (lo hi : ℕ) : ℕ := (S.filter fun i => lo ≤ i ∧ i < hi).card

/-- Test E (6): `p ≤ L ≤ n-w`, `V ⊆ [0,n-w)`, `Q` is at most the number of
positions outside `U` in `[n-w,n)`, and with `A = |U ∩ [p,n)|`,
`B = |V ∩ [L,n)|`, `S = A+B`: `S ≥ p`, `S+L+Q ≥ n+G/1000`, and
`A+Q ≥ p` or `S+Q+p ≥ n-w` (verbatim copy of `SixFifths.Cut.TestE`). -/
def TestE (n G p L w Q : ℕ) (U V : Finset ℕ) : Prop :=
  p ≤ L ∧ L + w ≤ n ∧ (∀ x ∈ V, x + w < n) ∧ Q ≤ ((Ico (n - w) n).filter (· ∉ U)).card ∧
  p ≤ countIn U p n + countIn V L n ∧
  1000 * n + G ≤ 1000 * (countIn U p n + countIn V L n + L + Q) ∧
  (p ≤ countIn U p n + Q ∨ n ≤ countIn U p n + countIn V L n + Q + p + w)

end SixFifths.ETest
