module

public import ArithDigitProduct

/-! Return from the discounted product to the normalized Fourier norm.
Each fixed digit is charged one window length, independent of the prime. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p n : ℕ} [Fact p.Prime]

def freqEquiv (p : ℕ) [Fact p.Prime] : Fin p ≃ ZMod p :=
  Equiv.ofBijective (fun i => -(i.val : ZMod p)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_fin,ZMod.card]⟩
    intro i j h
    have hh := congrArg ZMod.val (neg_injective h)
    rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at hh
    exact Fin.ext hh)

theorem coefficient_norm (hp : 2^n < p) (l r : ℕ) (s : Finset (Fin n)) (u : ↥s → F) :
    ‖coefficients ((cell s u).image (encode p)) (-(r : ZMod p))‖ =
      (p:ℝ)⁻¹ * (((2:ℝ)^l)^s.card *
        ∏ i ∈ range n, discount p l (s.image Fin.val) r i) := by
  rw [coefficient_prod hp,norm_mul,norm_inv,Complex.norm_natCast,norm_prod,
    ← Fin.prod_univ_eq_prod_range]
  have he : (∏ i : Fin n, if i ∈ s then (2:ℝ)^l else 1) = ((2:ℝ)^l)^s.card := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [← he,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [component_norm,discount]
  have hi : i.val ∈ s.image Fin.val ↔ i ∈ s := by simp [Fin.val_inj]
  by_cases h : i ∈ s <;> simp [hi,h]

theorem sparse_norm (l d : ℕ) (hp : 2^(l*d) < p)
    (s : Finset (Fin (l*d))) (u : ↥s → F) :
    (∑ r, ‖coefficients ((cell s u).image (encode p)) r‖) ≤
      3 * ((2:ℝ)^l)^s.card * (4*(l+1:ℝ))^d := by
  have hn : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← (freqEquiv p).sum_comp (fun r => ‖coefficients ((cell s u).image (encode p)) r‖)]
  change (∑ r : Fin p, ‖coefficients ((cell s u).image (encode p)) (-(r.val:ZMod p))‖) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun r => ‖coefficients ((cell s u).image (encode p)) (-(r:ZMod p))‖)]
  simp_rw [coefficient_norm hp l,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (grid (s.image Fin.val) l d hp.le) (by positivity)) (by positivity)).trans_eq ?_
  field_simp

theorem sparse_budget {l d b : ℕ} (hp : 2^(l*d) < p) :
    DigitBudget p (l*d) b (3 * ((2:ℝ)^l)^(8*b) * (4*(l+1:ℝ))^d) := by
  apply digit_budget
  intro s hs u
  exact (sparse_norm l d hp s u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hs)
      (by norm_num)) (by positivity))

end Arithmetic
