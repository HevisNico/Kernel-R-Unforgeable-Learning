module

public import ArithBox

/-! Translate the common origin once. Each cube direction is the difference
between two independent draws in its own coordinate system. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {I A V : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  [AddCommGroup V] [Fintype V]

def offset (u : I → A → V) (z : I → A) := ∑ i, u i (z i)
def dirs (u : I → A → V) (z w : I → A) (i : I) := u i (w i) - u i (z i)
def cube (f : V → ℝ) (h : I → V) :=
  𝔼 x, ∏ t ∈ (univ : Finset I).powerset, f (x + ∑ i ∈ t, h i)

omit [Fintype A] [Nonempty A] [Fintype V] in
theorem offset_eq (u : I → A → V) (z w : I → A) (t : Finset I) :
    offset u (t.piecewise w z) = offset u z + ∑ i ∈ t, dirs u z w i := by
  have he : ∑ i ∈ t, dirs u z w i = ∑ i, if i ∈ t then dirs u z w i else 0 := by
    rw [← sum_filter]; simp
  rw [he,offset,offset,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases hi : i ∈ t <;> simp [piecewise,hi,dirs]

omit [Nonempty A] in
theorem translate_box (u : I → A → V) (f : V → ℝ) :
    (𝔼 x, box univ (fun z => f (x + offset u z))) = 𝔼 z, 𝔼 w, cube f (dirs u z w) := by
  unfold box
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [expect_comm]
  apply expect_congr rfl
  intro w _
  simp_rw [offset_eq,← add_assoc]
  exact Fintype.expect_equiv (Equiv.addRight (offset u z)) _ _ (fun _ => rfl)

theorem translated (u : I → A → V) (f : V → ℝ) (g : V → I → (I → A) → ℝ)
    (hg : ∀ x, Omits univ (g x)) :
    (𝔼 x, 𝔼 z, f (x + offset u z) * ∏ j, g x j z)^(2^Fintype.card I) ≤
      𝔼 z, 𝔼 w, cube f (dirs u z w) := by
  rw [← translate_box,← card_univ]
  refine (avg_pow _ _).trans ?_
  exact expect_le_expect fun x _ => box_inequality _ _ _ (hg x)

end Arithmetic
