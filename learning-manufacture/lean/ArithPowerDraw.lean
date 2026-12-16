module

public import ArithPower

/-! Separate the first directions from the final draw. Conditioned on
an independent prefix the last draw is charged only for hitting the radical. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E A I : Type} [Field E] [Fintype E] [Algebra F E] [Fintype I] [DecidableEq I]
  [Fintype A] [Nonempty A] {χ : Mask E}

omit [Algebra F E] [Fintype E] in
theorem prefix_failure (s : Finset I) (u : I → A → E)
    (hu : ∀ i, Function.Injective (u i)) (z : I → A) :
    prob (fun w => disc s (dirs u z w) = 0) ≤ ((2^s.card-1:ℕ):ℝ)/Fintype.card A := by
  let T := s.powerset.erase ∅
  have hc : T.card = 2^s.card-1 := by
    unfold T
    rw [card_erase_of_mem (by simp),card_powerset]
  rw [← hc,← mul_one_div]
  refine union_bound T (fun t w => ∑ i ∈ t, dirs u z w i = 0) ?_ ?_
  · intro w hw
    by_contra! h
    exact disc_nonzero (fun t ht hn => h t (mem_erase.mpr ⟨hn.ne_empty,ht⟩)) hw
  exact fun t ht => one_atom u hu z t (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)

omit [Field E] [Fintype E] [Algebra F E] [Nonempty A] in
theorem atom_set (b : Finset E) (g : A → E) (hg : Function.Injective g) :
    prob (fun x => g x ∈ b) ≤ (b.card:ℝ)/Fintype.card A := by
  have he : (univ.filter (fun x => g x ∈ b)).card ≤ b.card := by
    rw [← card_image_of_injective _ hg]
    exact card_le_card (image_subset_iff.mpr (fun x hx => (mem_filter.mp hx).2))
  rw [prob,expect_eq_sum_div_card,card_univ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh (x : A) : ind (g x ∈ b) = if g x ∈ b then 1 else 0 := by
    by_cases h : g x ∈ b <;> simp [h,ind]
  simp_rw [hh]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast he

theorem power_entry (hχ : χ ≠ 0) (u : I → A → E) (hu : ∀ i, Function.Injective (u i))
    (i : I) (z w : I → A) (hd : disc (univ.erase i) (dirs u z w) ≠ 0) :
    (𝔼 a, |cube (power χ (Fintype.card I)) (dirs u z (Function.update w i a))|) ≤
      (2:ℝ)^(2*Fintype.card I)/Fintype.card A := by
  obtain ⟨bad,hb,hg⟩ := power_cover hχ i _ hd
  let g := fun a => u i a - u i (z i)
  have hi : Function.Injective g := fun a b he => hu i (sub_left_inj.mp he)
  refine le_trans ?_ ((atom_set bad g hi).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hb) (by positivity)))
  apply expect_le_expect
  intro a _
  by_cases ha : g a ∈ bad
  · rw [ind,ite_eq_left ha]
    exact cube_bound (fun _ => (abs_sign _).le) _
  have hh := hg (dirs u z (Function.update w i a))
    (fun j hj => by simp [dirs,hj]) (by simpa only [dirs,Function.update_self] using ha)
  rw [hh,abs_zero]; exact indicator_nonneg _

theorem power_average (hχ : χ ≠ 0) (u : I → A → E) (hu : ∀ i, Function.Injective (u i))
    (i : I) (z : I → A) :
    (𝔼 w, |cube (power χ (Fintype.card I)) (dirs u z w)|) ≤
      (2:ℝ)^(2*Fintype.card I)/Fintype.card A +
      ((2^(Fintype.card I-1)-1:ℕ):ℝ)/Fintype.card A := by
  let s := (univ : Finset I).erase i
  have he : s.card = Fintype.card I - 1 := by rw [card_erase_of_mem (mem_univ i),card_univ]
  rw [resample_at i,← he]
  refine le_trans ?_ (add_le_add_right (prefix_failure s u hu z) _)
  rw [prob,← Fintype.expect_const (ι := I → A) ((2:ℝ)^(2*Fintype.card I)/Fintype.card A),
    ← expect_add_distrib]
  apply expect_le_expect
  intro w _
  by_cases hd : disc s (dirs u z w) = 0
  · rw [ind,ite_eq_left hd]
    exact (expect_le univ_nonempty (fun _ _ => cube_bound (fun _ => (abs_sign _).le) _)).trans
      (le_add_of_nonneg_left (by positivity))
  exact (power_entry hχ u hu i z w hd).trans (le_add_of_nonneg_right (indicator_nonneg _))

end Arithmetic
