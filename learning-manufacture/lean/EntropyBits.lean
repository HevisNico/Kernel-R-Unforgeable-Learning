module

public import SharpTime

/-! Self-information and Shannon entropy in bits under the uniform input law. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Full
open Binary Quartic
open scoped BigOperators Classical

variable {X Q : Type} [Fintype X] [Nonempty X] (z : X → Q)

def mass (q : Q) : ℝ := ((Finset.univ.filter fun x => z x = q).card : ℝ) / Fintype.card X

def surprise (x : X) := -Real.logb 2 (mass z (z x))

def entropy := 𝔼 x, surprise z x

theorem mass_pos (x : X) : 0 < mass z (z x) := by
  have a : 0 < (Finset.univ.filter fun y => z y = z x).card :=
    Finset.card_pos.mpr ⟨x,by simp⟩
  unfold mass
  positivity

theorem surprise_nonneg (x : X) : 0 ≤ surprise z x := by
  have h : mass z (z x) ≤ 1 := by
    rw [mass,div_le_one (by positivity)]
    exact_mod_cast Finset.card_le_univ _
  have u := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (mass_pos z x) h
  simpa [surprise] using u

theorem entropy_nonneg : 0 ≤ entropy z :=
  Finset.expect_nonneg fun x _ => surprise_nonneg z x

variable [Fintype Q]

def typical (W : ℕ) := Finset.univ.filter fun q => (1:ℝ) / 2^W ≤ mass z q

theorem typical_size (W : ℕ) : (typical z W).card ≤ 2^W := by
  have total : ∑ q, mass z q = 1 := by
    unfold mass
    rw [← Finset.sum_div]
    have h := Finset.sum_fiberwise Finset.univ z (fun _ => (1:ℝ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at h
    rw [h,div_self (by positivity)]
  have h := Finset.sum_le_sum (s := typical z W) fun q hq => (Finset.mem_filter.mp hq).2
  have u := h.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun q _ _ => by unfold mass; positivity)).trans_eq total)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one (by positivity)] at u
  exact_mod_cast u

theorem atypical (x : X) (W : ℕ) (h : z x ∉ typical z W) : (W:ℝ) ≤ surprise z x := by
  have u : mass z (z x) ≤ (1:ℝ)/2^W :=
    le_of_not_ge fun a => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (mass_pos z x) u
  rw [one_div,Real.logb_inv,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at e
  unfold surprise
  linarith

end ProbeBounds.Time.Full
