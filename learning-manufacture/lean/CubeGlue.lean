module

public import CubeLaw

/-! Average over fixed old coins first, then over independent auxiliary rows. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words
open scoped BigOperators Classical

variable {J K X Y : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
  {d : ℕ} {δ ε : ℝ}

theorem mean [Nonempty X] {f g : X → ℝ} (h : ∀ x, |f x - g x| ≤ δ) :
    |(𝔼 x, f x) - 𝔼 x, g x| ≤ δ := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ => h x)

theorem mixture [Nonempty X] {f : X → Y → J → A} (h : ∀ x, Gap (f x) d δ) :
    Gap (fun z : X × Y => f z.1 z.2) d δ := by
  intro T ht
  rw [pair,← Fintype.expect_const (ι := X) (uniform T)]
  exact mean fun x => h x T ht

theorem glue [Nonempty X] {f : X → J → A} {g : X → Y → K → A}
    (hf : Gap f d δ) (hg : ∀ x, Gap (g x) d ε) :
    Gap (fun z : X × Y => Sum.elim (f z.1) (g z.1 z.2)) d (ε+δ) := by
  intro T ht
  let V (u : J → A) (v : K → A) := T (Sum.elim u v)
  have left (v : K → A) : Poly hot d (fun u => V u v) := by
    refine ht.substitute (fun u => Sum.elim u v) ?_
    rintro ⟨j|k,a⟩
    · exact .coord (j,a)
    exact .weaken (by decide : 0 ≤ 1) (.const (decide (v k = a)))
  have right (u : J → A) : Poly hot d (V u) := by
    refine ht.substitute (Sum.elim u) ?_
    rintro ⟨j|k,a⟩
    · exact .weaken (by decide : 0 ≤ 1) (.const (decide (u j = a)))
    exact .coord (k,a)
  have a : |(𝔼 x, 𝔼 y, bit (V (f x) (g x y))) - 𝔼 x, 𝔼 v, bit (V (f x) v)| ≤ ε :=
    mean fun x => hg x _ (right _)
  have b : |(𝔼 v, 𝔼 x, bit (V (f x) v)) - 𝔼 v, 𝔼 u, bit (V u v)| ≤ δ :=
    mean fun v => hf _ (left v)
  rw [Finset.expect_comm (f := fun v x => bit (V (f x) v)),Finset.expect_comm
    (f := fun v u => bit (V u v))] at b
  rw [pair,uniform,← avg (Equiv.sumArrowEquivProdArrow J K A).symm (fun w => bit (T w)),pair]
  exact (abs_sub_le _ _ _).trans (add_le_add a b)

end GrowingDegree.Cube
