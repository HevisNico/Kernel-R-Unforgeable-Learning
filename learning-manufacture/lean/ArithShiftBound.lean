module

public import ArithShiftFourier

/-! For up to sixteen distinct factors, a fourth-root saving in
the prime is sufficient. The estimate is uniform in the additive character. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p t u : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {c : J → ZMod p}

theorem total (hc : Function.Injective c) (hj : Fintype.card J ≤ 16)
    (ht : 1024 ≤ t) (hp : t^2 ≤ p) (i : J) :
    (∑ h, |overlap c h|) * (t:ℝ) ≤ 4096*(p:ℝ)^2 := by
  let s := exceptions c i
  have he (h) : |overlap c h| * (t:ℝ) ≤
      2048*p + if h ∈ s then (p:ℝ)*t else 0 := by
    split
    · exact (mul_le_mul_of_nonneg_right (overlap_trivial c h) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
    next h' => rw [add_zero]; exact overlap_bound c hc hj ht hp i h'
  rw [sum_mul]
  refine (sum_le_sum (fun h _ => he h)).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    ZMod.card,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hs : (s.card:ℝ) ≤ 16 := by
    exact_mod_cast (show s.card ≤ 16 from card_image_le.trans (card_univ.le.trans hj))
  have hl : (t:ℝ) ≤ p := by exact_mod_cast (show t ≤ p by nlinarith)
  have hh := mul_le_mul hs (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) p))
    (by positivity) (by norm_num)
  nlinarith only [hh,sq_nonneg (p:ℝ)]

theorem estimate [Nonempty J] (hc : Function.Injective c) (hj : Fintype.card J ≤ 16)
    (hu : 1024 ≤ u^2) (hp : (u^2)^2 ≤ p) (ψ : AddChar (ZMod p) ℂ) :
    ‖∑ x : ZMod p, ψ x * (factors c x : ℂ)‖ * (u:ℝ) ≤ 64*p := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,← Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_right (square_bound c ψ) (by positivity)).trans
    (by norm_num; simpa only [Nat.cast_pow] using total hc hj hu hp (Classical.arbitrary J))

end CharacterSum

end Arithmetic
