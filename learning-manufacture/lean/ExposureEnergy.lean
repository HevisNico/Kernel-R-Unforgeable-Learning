module

public import ExposureCollisionMoment

/-! The centred empirical histogram has squared norm equal to the sum of
the diagonal variance and all ordered off-diagonal collisions. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {V J : Type} [Fintype V] [AddCommGroup V] [DecidableEq J] [Fintype J]

def hist (z : J → V) (y : V) := ∑ i, symbol y true (z i)

theorem symbol_sum (x : V) : ∑ y, symbol y true x = 0 := by
  simp [symbol,sum_sub_distrib,Fintype.card_ne_zero]

theorem symbol_dot (x z : V) :
    ∑ y, symbol y true x * symbol y true z = symbol z true x := by
  calc
    _ = ∑ y, (symbol y true x * (if z = y then 1 else 0) -
        symbol y true x * (Fintype.card V:ℝ)⁻¹) :=
      sum_congr rfl fun y _ => by simp [symbol,mul_sub]
    _ = _ := by simp [mul_ite,sum_sub_distrib,← sum_mul,symbol_sum]

theorem energy (z : J → V) :
    ∑ y, hist z y ^ 2 = collision z + Fintype.card J * (1-(Fintype.card V:ℝ)⁻¹) := by
  let f := fun p : J × J => symbol (z p.2) true (z p.1)
  have he : ∑ y, hist z y ^ 2 = ∑ p, f p := by
    simp only [hist,sq,sum_mul_sum,Fintype.sum_prod_type,f]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_comm]; simp only [symbol_dot]
  rw [he,← sum_filter_add_sum_filter_not univ (fun p : J × J => p.1 ≠ p.2)]
  congr 1
  · rw [sum_subtype _ (p := fun p : J × J => p.1 ≠ p.2) (by simp)]
    exact sum_congr rfl fun e _ => by simp [f,edge_eq,symbol]
  simp only [not_not]
  rw [sum_filter]
  simp [Fintype.sum_prod_type,f,symbol,mul_sub]

omit [DecidableEq J] in
theorem histogram_test (z : J → V) (b : V → Bool) :
    ∑ y, (2*flag (b y)-1) * hist z y = 2*∑ i, post b (z i) := by
  simp only [hist,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [sub_mul,one_mul,sum_sub_distrib,symbol_sum,sub_zero,mul_assoc,← mul_sum]
  congr 1
  simp [symbol,post,mul_sub,sum_sub_distrib,mul_ite,← sum_mul,expect_eq_sum_div_card,
    div_eq_mul_inv]

end Exposure
