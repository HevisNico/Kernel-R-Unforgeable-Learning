module

public import ArithShiftProduct

/-! Complete autocorrelation cancellation for any product of up to
sixteen distinct quadratic character shifts. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p t : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (c : J → ZMod p)

theorem product_eval (x z : ZMod p) :
    character ((poly c univ z).eval x) = factors c (x+z) := by
  simp only [poly,eval_prod,Polynomial.eval_add,eval_X,eval_C,← add_assoc,character,factors,map_prod,
    Int.cast_prod]

def overlap (h : ZMod p) := ∑ x, factors c x * factors c (x+h)

theorem translate_sum (i : J) (h : ZMod p) :
    overlap c h = ∑ x, character ((X * rest c i h).eval x) := by
  unfold overlap
  rw [← Equiv.sum_comp (Equiv.addRight (-c i)) (fun x => factors c x * factors c (x+h))]
  apply sum_congr rfl
  intro x _
  rw [doubled,eval_mul]
  have he (u v : ZMod p) : character (u*v) = character u * character v := by
    simp only [character,map_mul,Int.cast_mul]
  rw [he,product_eval,product_eval,← add_assoc]
  rfl

theorem overlap_bound (hc : Function.Injective c) (hj : Fintype.card J ≤ 16)
    (ht : 1024 ≤ t) (hp : t^2 ≤ p) (i : J) {h : ZMod p} (hh : h ∉ exceptions c i) :
    |overlap c h| * (t:ℝ) ≤ 2048*p := by
  rw [translate_sum c i]
  exact cancel (simple c hc i hh) (doubled_degree c hj i h) ht hp

theorem overlap_trivial (h : ZMod p) : |overlap c h| ≤ p := by
  have he (x : ZMod p) : |factors c x| ≤ 1 := by
    rw [factors,abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro j _
    by_cases hz : x+c j = 0
    · simp [character,hz]
    simpa only [residue,ite_eq_right hz] using (residue_abs (x+c j)).le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    fun x _ => (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) (he x)).trans (he (x+h)))).trans ?_)
  simp

end CharacterSum

end Arithmetic
